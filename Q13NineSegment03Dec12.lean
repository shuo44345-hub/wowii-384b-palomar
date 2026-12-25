module

public import Q13NineLedgerDec12
public import Q13NineTicket0262Dec12
public import Q13NineTicket0268Dec12
public import Q13NineTicket0269Dec12
public import Q13NineTicket0270Dec12
public import Q13NineTicket0272Dec12
public import Q13NineTicket0273Dec12
public import Q13NineTicket0274Dec12
public import Q13NineTicket0275Dec12
public import Q13NineTicket0276Dec12
public import Q13NineTicket0277Dec12
public import Q13NineTicket0278Dec12
public import Q13NineTicket0280Dec12
public import Q13NineTicket0283Dec12
public import Q13NineTicket0287Dec12
public import Q13NineTicket0288Dec12
public import Q13NineTicket0293Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0262 : Issued [2092336,2093488,2094384,2094640,2095649,2096161] :=
  attach a0262 (attach a0263 (attach a0264 (attach a0265 (attach a0266 (attach a0267 (empty))))))
theorem batch0268 : Issued [40496] :=
  attach a0268 (empty)
theorem batch0269 : Issued [44336] :=
  attach a0269 (empty)
theorem batch0270 : Issued [120368,185904] :=
  attach a0270 (attach a0271 (empty))
theorem batch0272 : Issued [347440] :=
  attach a0272 (empty)
theorem batch0273 : Issued [377968] :=
  attach a0273 (empty)
theorem batch0274 : Issued [412976] :=
  attach a0274 (empty)
theorem batch0275 : Issued [1089072] :=
  attach a0275 (empty)
theorem batch0276 : Issued [1092912] :=
  attach a0276 (empty)
theorem batch0277 : Issued [1125672] :=
  attach a0277 (empty)
theorem batch0278 : Issued [1127592,242992] :=
  attach a0278 (attach a0279 (empty))
theorem batch0280 : Issued [380208,433712,437552] :=
  attach a0280 (attach a0281 (attach a0282 (empty)))
theorem batch0283 : Issued [439472,448048,452144,496752] :=
  attach a0283 (attach a0284 (attach a0285 (attach a0286 (empty))))
theorem batch0287 : Issued [504865] :=
  attach a0287 (empty)
theorem batch0288 : Issued [644656,714288,839216,871728,902256] :=
  attach a0288 (attach a0289 (attach a0290 (attach a0291 (attach a0292 (empty)))))
theorem batch0293 : Issued [985456] :=
  attach a0293 (empty)
theorem segment03 : Issued [2092336,2093488,2094384,2094640,2095649,2096161,40496,44336,120368,185904,347440,377968,412976,1089072,1092912,1125672,1127592,242992,380208,433712,437552,439472,448048,452144,496752,504865,644656,714288,839216,871728,902256,985456] :=
  chain (chain (chain (chain (batch0262) (batch0268)) (chain (batch0269) (batch0270))) (chain (chain (batch0272) (batch0273)) (chain (batch0274) (batch0275)))) (chain (chain (chain (batch0276) (batch0277)) (chain (batch0278) (batch0280))) (chain (chain (batch0283) (batch0287)) (chain (batch0288) (batch0293))))
#print axioms segment03
end Formal384b.Q13NineWord
