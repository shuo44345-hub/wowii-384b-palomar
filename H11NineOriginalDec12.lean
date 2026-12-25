module

public import H11NineKeepDec12

@[expose] public section

namespace Formal384b.H11Carry
open H11SinglePendant H11Rank H11Reserve Q13Nine
variable {n : Nat}

/-- Any original graph with at least thirteen ranks and at most eleven
    high sites reduces to the uniform nine-site combinatorial law.
    There is no restriction on the number or placement of low vertices. -/
theorem original (law : NineWideLaw) (G : Graph n)
    (q : 13 ≤ triangleValueCount G) (h : G.highCount ≤ 11) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n-7) ∧
      gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have cap := G.triangleValueCount_le_highCount_add_two
  have eq : triangleValueCount G = 13 := by omega
  have gm : gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
    by_contra bad
    obtain ⟨C⟩ := choose G eq (by omega) bad
    obtain ⟨T,ok,size,bound⟩ := C.finish law
    exact bad (by rw [eq]; exact bound)
  obtain ⟨S,hs,many⟩ := (target_iff_omittable G).mp gm
  let W := ((List.finRange n).filter S).toFinset
  have card : W.card = cardinal S := List.toFinset_card_of_nodup
    (List.filter_sublist.nodup (List.nodup_finRange n))
  have avoid (v : Fin n) (h : v ∈ W) : Avoids G W v := by
    obtain ⟨a,b,ab,va,vb,ao,bo⟩ := hs v (by simpa [W] using h)
    exact ⟨a,b,ab,va,vb,by simp [W,ao],by simp [W,bo]⟩
  obtain ⟨T,ok,size,_⟩ := restrictOmit G W 7 (by omega) avoid
  have co := cardinal_complement T
  exact ⟨⟨complement T,(omittable_complement_iff G T).mp ok,by omega⟩,gm⟩

#print axioms original
end Formal384b.H11Carry
