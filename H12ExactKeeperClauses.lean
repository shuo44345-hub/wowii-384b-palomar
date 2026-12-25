module

public import Std

@[expose] public section

/- Only the finite graph/keeper clause interface. No certified profile is
   re-solved or imported here. The Python encoder uses itertools.combinations
   on labels 0,...,10 in exactly the lexicographic order below. -/
namespace H12ExactKeeperClauses

abbrev V := Fin 11
abbrev Edges := V → V → Bool
abbrev Side := V → Bool
def population (d : Side) := ((List.finRange 11).filter d).length
def candidate (d : Side) :=
  population d = 5 ∧ (d 0 = true ∨ d 1 = true)
def two (E : Edges) (d : Side) (x : V) :=
  ∃ y z : V, y < z ∧ d y = true ∧ d z = true ∧ E x y = true ∧ E x z = true
def FiveKeep (E : Edges) :=
  ∃ d : Side, candidate d ∧ ∀ x : V, d x = false → two E d x

/- w corresponds to the positive witness variable for the row d and its
   outside vertex x. The second part is its six-by-ten guarded binary test:
   [-w, -edge(x,y), -edge(x,z)] for y<z in d. -/
def FailRows (E : Edges) (w : Side → V → Bool) :=
  (∀ d, candidate d → ∃ x, d x = false ∧ w d x = true) ∧
  (∀ d, candidate d → ∀ x, d x = false → w d x = true →
    ∀ y z : V, y < z → d y = true → d z = true →
      ¬ (E x y = true ∧ E x z = true))

theorem noKeeperHasWitnessBits (E : Edges) (none : ¬ FiveKeep E) :
    ∃ w, FailRows E w := by
  classical
  let w : Side → V → Bool := fun d x => decide (¬ two E d x)
  refine ⟨w,?_,?_⟩
  · intro d hd
    apply Classical.byContradiction
    intro notRow
    apply none
    refine ⟨d,hd,?_⟩
    intro x hx
    apply Classical.byContradiction
    intro notTwo
    apply notRow
    exact ⟨x,hx,by simp [w,notTwo]⟩
  · intro d _ x _ wx y z yz dy dz pair
    have bad : ¬ two E d x := by simpa [w] using wx
    exact bad ⟨y,z,yz,dy,dz,pair.1,pair.2⟩

theorem witnessBitsExcludeKeeper (E : Edges) (w : Side → V → Bool)
    (rows : FailRows E w) : ¬ FiveKeep E := by
  rintro ⟨d,hd,guards⟩
  obtain ⟨x,hx,wx⟩ := rows.1 d hd
  obtain ⟨y,z,yz,dy,dz,xy,xz⟩ := guards x hx
  exact rows.2 d hd x hx wx y z yz dy dz ⟨xy,xz⟩

theorem keeperIffNoBadRows (E : Edges) :
    FiveKeep E ↔ ¬ ∃ w, FailRows E w := by
  classical
  constructor
  · intro keep bad
    obtain ⟨w,rows⟩ := bad
    exact witnessBitsExcludeKeeper E w rows keep
  · intro reject
    apply Classical.byContradiction
    intro notKeep
    exact reject (noKeeperHasWitnessBits E notKeep)

def orderedID (x y : V) : Nat := x.val * (21 - x.val) / 2 + (y.val - x.val)
def sortedEdges : List (V × V) :=
  (List.finRange 11).flatMap fun x =>
    ((List.finRange 11).filter fun y => decide (x < y)).map fun y => (x,y)

/- Small, kernel-reduced check of the 55 variable indices ONLY: not the
   133-case graph result and not native_decide. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem orderedLookup :
    ∀ x y : V, x < y → 0 < orderedID x y ∧ orderedID x y ≤ 55 ∧
      sortedEdges[orderedID x y - 1]? = some (x,y) := by decide

def edgeWord (E : Edges) (k : Nat) : Bool :=
  if k = 0 then false else
    match sortedEdges[k-1]? with
    | some (x,y) => E x y
    | none => false

def decode (v : Nat → Bool) (x y : V) : Bool :=
  if x < y then v (orderedID x y) else
  if y < x then v (orderedID y x) else false

theorem decodePhysicalWord (E : Edges) (symm : ∀ x y, E x y = E y x)
    (loops : ∀ x, E x x = false) : decode (edgeWord E) = E := by
  funext x y
  by_cases xy : x < y
  · obtain ⟨pos,_,hit⟩ := orderedLookup x y xy
    have nz : orderedID x y ≠ 0 := Nat.ne_of_gt pos
    simp [decode,xy,edgeWord,nz,hit]
  · by_cases yx : y < x
    · obtain ⟨pos,_,hit⟩ := orderedLookup y x yx
      have nz : orderedID y x ≠ 0 := Nat.ne_of_gt pos
      simpa [decode,xy,yx,edgeWord,nz,hit] using symm y x
    · have eq : x = y := by
        apply Fin.ext
        have hxy : ¬ x.val < y.val := xy
        have hyx : ¬ y.val < x.val := yx
        omega
      subst y
      simp [decode,loops x]

#print axioms H12ExactKeeperClauses.keeperIffNoBadRows
#print axioms H12ExactKeeperClauses.orderedLookup
#print axioms H12ExactKeeperClauses.decodePhysicalWord
end H12ExactKeeperClauses
