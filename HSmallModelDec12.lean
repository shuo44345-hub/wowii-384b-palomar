module

public import HSmallChartDec12

@[expose] public section
namespace Formal384b.OddBonus
open H11SinglePendant (actualHigh actualHighCard)
open H11Carry (Pack pack)
open K7Integrated (Covered)
open OddTest (Matrix Model Certified ranks)
open FreeEar (Paid Win)
variable {n h : Nat} {G : Graph n} {P : Pack G} {A : Matrix}
set_option maxHeartbeats 240000

theorem model (C : Case G P) (B : Chart G h A) : Model h A (ranks h A) B.d := by
  constructor
  · intro i hi
    rw [B.exactRank hi]
    exact C.ranks.2 _ (B.inside i hi)
  · intro i hi
    exact C.bound (B.inside i hi)
  · intro i hi j hj eq
    rw [B.exactRank hi,B.exactRank hj] at eq
    exact B.inject i hi j hj (C.ranks.1 (B.inside i hi) (B.inside j hj) eq)
  · intro i hi j hj di dj
    exact B.inject i hi j hj (C.distinct (B.inside i hi) (B.inside j hj) di dj)
  · obtain ⟨x,xh,nz⟩ := C.nonzero
    obtain ⟨i,hi,rfl⟩ := B.onto x xh
    exact ⟨i,hi,nz⟩
  · intro K count ok
    have upper := B.size_le ok.1
    exact C.small (B.subset ok.2.1) (by rw [B.size]; omega) (B.good ok)
  intro i hi nz e he
  obtain ⟨x,xh,dx,edge,avoid,mate⟩ := C.partner (B.inside i hi) nz (B.inside e he)
  obtain ⟨j,hj,rfl⟩ := B.onto x xh
  refine ⟨j,hj,dx,?_,?_,?_⟩
  · rw [B.edges i hi j hj] at edge
    exact edge.imp (B.inject i hi j hj) id
  · intro two
    have ne := avoid two
    exact ⟨fun eq => ne.1 (congrArg B.atV eq),fun eq => ne.2 (congrArg B.atV eq)⟩
  intro K ik jk count ok
  have upper := B.size_le ok.1
  exact C.withTip (B.subset ok.2.1) (by rw [B.size]; omega)
    (B.good ok) mate (B.member ik) (B.member jk)

theorem close {cat : List Nat} (cover : Covered h cat) (bank : Certified h cat)
    (G : Graph n) (size : G.highCount = h) (pos : 0 < h)
    (tight : triangleValueCount G = G.highCount + 2) (paid : Paid G) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  by_contra bad
  obtain ⟨P⟩ := pack G bad
  have C : Case G P := ⟨bad,paid,tight⟩
  obtain ⟨g,hg,⟨B⟩⟩ := align cover G size pos
  exact OddTest.contradiction bank hg (model C B)

#print axioms model
#print axioms close
end Formal384b.OddBonus
