module

public import Q13NineLedgerDec12
public import Q13NineTicket0294Dec12
public import Q13NineTicket0295Dec12
public import Q13NineTicket0301Dec12
public import Q13NineTicket0303Dec12
public import Q13NineTicket0307Dec12
public import Q13NineTicket0310Dec12
public import Q13NineTicket0311Dec12
public import Q13NineTicket0315Dec12
public import Q13NineTicket0318Dec12
public import Q13NineTicket0320Dec12
public import Q13NineTicket0322Dec12
public import Q13NineTicket0325Dec12
public import Q13NineTicket0333Dec12
public import Q13NineTicket0340Dec12
public import Q13NineTicket0348Dec12
public import Q13NineTicket0356Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0294 : Issued [985704] :=
  attach a0294 (empty)
theorem batch0295 : Issued [1016418,1168944,1234480,1396016,1426544,1461552] :=
  attach a0295 (attach a0296 (attach a0297 (attach a0298 (attach a0299 (attach a0300 (empty))))))
theorem batch0301 : Issued [1613360,1617200] :=
  attach a0301 (attach a0302 (empty))
theorem batch0303 : Issued [1619120,1684513,1723696,1842352] :=
  attach a0303 (attach a0304 (attach a0305 (attach a0306 (empty))))
theorem batch0307 : Issued [1848484,1877092,1879073] :=
  attach a0307 (attach a0308 (attach a0309 (empty)))
theorem batch0310 : Issued [2064451] :=
  attach a0310 (empty)
theorem batch0311 : Issued [122672,128804,259376,380272] :=
  attach a0311 (attach a0312 (attach a0313 (attach a0314 (empty))))
theorem batch0315 : Issued [380706,450096,453936] :=
  attach a0315 (attach a0316 (attach a0317 (empty)))
theorem batch0318 : Issued [455856,513584] :=
  attach a0318 (attach a0319 (empty))
theorem batch0320 : Issued [521249,715568] :=
  attach a0320 (attach a0321 (empty))
theorem batch0322 : Issued [748328,750000,750248] :=
  attach a0322 (attach a0323 (attach a0324 (empty)))
theorem batch0325 : Issued [750372,775728,782881,906800,976432,990768,994608,1002800] :=
  attach a0325 (attach a0326 (attach a0327 (attach a0328 (attach a0329 (attach a0330 (attach a0331 (attach a0332 (empty))))))))
theorem batch0333 : Issued [1007848,1009200,1009953,1025136,1033328,1291568,1428784] :=
  attach a0333 (attach a0334 (attach a0335 (attach a0336 (attach a0337 (attach a0338 (attach a0339 (empty)))))))
theorem batch0340 : Issued [1482288,1486128,1488048,1496624,1500720,1514800,1518888,1520808] :=
  attach a0340 (attach a0341 (attach a0342 (attach a0343 (attach a0344 (attach a0345 (attach a0346 (attach a0347 (empty))))))))
theorem batch0348 : Issued [1545328,1549416,1553441,1693232,1727128,1744432,1748272,1758768] :=
  attach a0348 (attach a0349 (attach a0350 (attach a0351 (attach a0352 (attach a0353 (attach a0354 (attach a0355 (empty))))))))
theorem batch0356 : Issued [1759761] :=
  attach a0356 (empty)
theorem segment04 : Issued [985704,1016418,1168944,1234480,1396016,1426544,1461552,1613360,1617200,1619120,1684513,1723696,1842352,1848484,1877092,1879073,2064451,122672,128804,259376,380272,380706,450096,453936,455856,513584,521249,715568,748328,750000,750248,750372,775728,782881,906800,976432,990768,994608,1002800,1007848,1009200,1009953,1025136,1033328,1291568,1428784,1482288,1486128,1488048,1496624,1500720,1514800,1518888,1520808,1545328,1549416,1553441,1693232,1727128,1744432,1748272,1758768,1759761] :=
  chain (chain (chain (chain (batch0294) (batch0295)) (chain (batch0301) (batch0303))) (chain (chain (batch0307) (batch0310)) (chain (batch0311) (batch0315)))) (chain (chain (chain (batch0318) (batch0320)) (chain (batch0322) (batch0325))) (chain (chain (batch0333) (batch0340)) (chain (batch0348) (batch0356))))
#print axioms segment04
end Formal384b.Q13NineWord
