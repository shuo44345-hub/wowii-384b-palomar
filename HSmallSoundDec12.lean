module

public import HSmallCheckDec12
public import HSmallFocusDec12

@[expose] public section
namespace Formal384b.OddTest
set_option maxHeartbeats 270000

def Fits (h : Nat) (d : Nat → Nat) (L : Path) : Prop :=
  ∀ p ∈ L, p.1 < h ∧ d p.1 = p.2

def Enough (h : Nat) (A : Matrix) (d : Nat → Nat) (K : Guard) : Prop :=
  K.Nodup ∧ (∀ j ∈ K, j < h) ∧
    ∀ i < h, i ∉ K → 2 ≤ (K.filter (A i)).length + d i

structure Model (h : Nat) (A : Matrix) (R d : Nat → Nat) : Prop where
  lower : ∀ i < h, 2 ≤ R i + d i
  bound : ∀ i < h, d i ≤ 2
  unique : ∀ i < h, ∀ j < h, R i + d i = R j + d j → i = j
  double : ∀ i < h, ∀ j < h, 2 ≤ d i → 2 ≤ d j → i = j
  nz : ∃ i < h, 0 < d i
  small : ∀ K : Guard, 2*K.length+2 ≤ h → Enough h A d K → False
  point : ∀ i < h, 0 < d i → ∀ e < h, ∃ j < h, 0 < d j ∧
    (i = j ∨ A i j = true) ∧ (2 ≤ d i → i ≠ j ∧ e ≠ j) ∧
    ∀ K : Guard, i ∈ K → j ∈ K → 2*K.length ≤ h → Enough h A d K → False

variable {h : Nat} {A : Matrix} {R d : Nat → Nat} {L : Path} {i k : Nat}

theorem prev_sound (fit : Fits h d L) (yes : prev L i k = true) : k ≤ d i := by
  simp only [prev,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at yes
  rcases yes with rfl | ⟨p,hp,rfl,le⟩
  · exact Nat.zero_le _
  rw [(fit p hp).2]
  exact le

theorem permit (M : Model h A R d) (fit : Fits h d L) (hi : i < h) :
    allowed R L i (d i) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (M.lower i hi),List.all_eq_true.mpr ?_⟩
  intro p hp
  obtain ⟨lt,eq⟩ := fit p hp
  apply decide_eq_true
  rw [← eq]
  by_cases same : i = p.1
  · exact .inl same
  refine .inr ⟨fun e => same (M.unique i hi p.1 lt e),?_⟩
  by_contra no
  exact same (M.double i hi p.1 lt (by omega) (by omega))

theorem possible_sound {K : Guard} (fit : Fits h d L) (ok : possible h A L K = true) :
    Enough h A d K := by
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,List.contains_iff] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro i hi out
  have le := prev_sound fit ((ok.2 i hi).resolve_left out)
  omega

theorem ear_sound {e : Nat} {ks : List Guard}
    (M : Model h A R d) (fit : Fits h d L) (ok : ear h A L i e ks = true) : False := by
  simp only [ear,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨hi,he⟩,pos⟩,cover⟩ := ok
  obtain ⟨j,hj,nz,edge,two,no⟩ := M.point i hi (prev_sound fit pos) e he
  have hit := cover j hj
  have anyEdge : (i == j || A i j) = true := by simpa using edge
  rw [anyEdge] at hit
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff,
    beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at hit
  rcases hit with ((zero|⟨big,eq⟩)|⟨K,_,⟨⟨ik,jk⟩,cost⟩,good⟩)
  · have dz : d j = 0 := (fit (j,0) zero).2
    omega
  · have avoid := two (prev_sound fit big)
    exact eq.elim (Ne.symm avoid.1) (Ne.symm avoid.2)
  exact no K ik jk cost (possible_sound fit good)

theorem extend (fit : Fits h d L) (hi : i < h) (eq : d i = k) : Fits h d ((i,k)::L) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h'
  · exact ⟨hi,eq⟩
  exact fit p h'

theorem sound (M : Model h A R d) (T : Tree) (fit : Fits h d L)
    (ok : accept h A R L T = true) : False := by
  induction T generalizing L with
  | z => simp [accept] at ok
  | empty =>
    rw [accept] at ok
    obtain ⟨i,hi,pos⟩ := M.nz
    have none : (i,0) ∈ L :=
      List.contains_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
    have zero : d i = 0 := (fit _ none).2
    omega
  | save K =>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact M.small K ok.1 (possible_sound fit ok.2)
  | use i e ks =>
    rw [accept] at ok
    exact ear_sound M fit ok
  | cut i a b c ha hb hc =>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hi,x⟩,y⟩,z⟩ := ok
    have yes := permit M fit hi
    have bound := M.bound i hi
    rcases (show d i = 0 ∨ d i = 1 ∨ d i = 2 by omega) with eq|eq|eq
    · rw [eq] at yes
      exact ha (extend fit hi eq) (by simpa [yes] using x)
    · rw [eq] at yes
      exact hb (extend fit hi eq) (by simpa [yes] using y)
    rw [eq] at yes
    exact hc (extend fit hi eq) (by simpa [yes] using z)

theorem contradiction {cat : List Nat} {g : Nat} (bank : Certified h cat)
    (hg : g ∈ cat) (M : Model h (K7AtlasCover.rawEdge h g)
      (ranks h (K7AtlasCover.rawEdge h g)) d) : False := by
  obtain ⟨T,ok⟩ := bank g hg
  exact sound M T (L := []) (by simp [Fits]) ok

#print axioms sound
#print axioms contradiction
end Formal384b.OddTest
