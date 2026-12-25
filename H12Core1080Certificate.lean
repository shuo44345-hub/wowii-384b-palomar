module

public import H12OfficialLRAT

@[expose] public section

/- Physical 1080 proof SHA256 a0675dd753c8d2647c5c74d9f6a74eefcbb438c0f08880c045be97f6d5c71a8f.
   Take the backward closure of the empty clause; retain the order of all
   dependencies and RUP hints. Initial clause IDs 1--19 are, respectively,
   2144, 2154, 2164, 2174, 2184, 2194, 2204, 20994--20999, 21003--21008.
   Derived clause IDs 20--27 are 22842,22933,23009,23075,23135,23173,23182,23184.
   Variables are NOT compacted. The original release used Std's kernel theorem. -/

namespace H12Core1080
open Std.Tactic.BVDecide.LRAT
/- Lean 4.37 replaces the typed DefaultClause/LRAT internal API.
   Preserve the exact ordered signed clauses and RUP actions. This port uses a
   direct kernel proof of the same finite core. -/
def signedCore : H12OfficialLRAT.Formula := [
  [(false,218), (false,3), (false,12)],
  [(false,219), (false,4), (false,13)],
  [(false,220), (false,5), (false,14)],
  [(false,221), (false,6), (false,15)],
  [(false,222), (false,7), (false,16)],
  [(false,223), (false,8), (false,17)],
  [(true,218), (true,219), (true,220), (true,221), (true,222), (true,223)],
  [(true,3)],
  [(true,4)],
  [(true,5)],
  [(true,6)],
  [(true,7)],
  [(true,8)],
  [(true,12)],
  [(true,13)],
  [(true,14)],
  [(true,15)],
  [(true,16)],
  [(true,17)]]

def database := H12OfficialLRAT.toStd signedCore
def cone : Array IntAction := #[
  .addRup 20 #[-218] #[14,8,1],
  .addRup 21 #[-219] #[15,9,2],
  .addRup 22 #[-220] #[16,10,3],
  .addRup 23 #[-221] #[17,11,4],
  .addRup 24 #[-222] #[18,12,5],
  .addRup 25 #[223] #[24,20,21,22,23,7],
  .addRup 26 #[-17] #[25,13,6],
  .addEmpty 27 #[26,19]]

/- Direct kernel proof of the same finite UNSAT core. The six negative
   ternary clauses and twelve positive units force every variable
   218,...,223 to be false, contradicting the positive six-literal row.
   No computational checker verdict is assumed. The original RUP cone
   above is retained for provenance. -/
theorem noCore : ∀ w, ¬ H12OfficialLRAT.fullSat signedCore w := by
  intro w h
  have u3 := h [(true,3)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u3
  have u4 := h [(true,4)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u4
  have u5 := h [(true,5)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u5
  have u6 := h [(true,6)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u6
  have u7 := h [(true,7)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u7
  have u8 := h [(true,8)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u8
  have u12 := h [(true,12)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u12
  have u13 := h [(true,13)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u13
  have u14 := h [(true,14)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u14
  have u15 := h [(true,15)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u15
  have u16 := h [(true,16)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u16
  have u17 := h [(true,17)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth] at u17
  have t218 := h [(false,218),(false,3),(false,12)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, u3, u12] at t218
  have t219 := h [(false,219),(false,4),(false,13)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, u4, u13] at t219
  have t220 := h [(false,220),(false,5),(false,14)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, u5, u14] at t220
  have t221 := h [(false,221),(false,6),(false,15)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, u6, u15] at t221
  have t222 := h [(false,222),(false,7),(false,16)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, u7, u16] at t222
  have t223 := h [(false,223),(false,8),(false,17)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, u8, u17] at t223
  have last := h [(true,218),(true,219),(true,220),(true,221),(true,222),(true,223)] (by decide +kernel)
  simp [H12OfficialLRAT.sat, H12OfficialLRAT.truth, t218, t219, t220, t221, t222, t223] at last

#print axioms H12Core1080.noCore
end H12Core1080
