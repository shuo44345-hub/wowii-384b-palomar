module

public import Q13NineLedgerDec12
public import Q13NineTicket0803Dec12
public import Q13NineTicket0811Dec12
public import Q13NineTicket0815Dec12
public import Q13NineTicket0819Dec12
public import Q13NineTicket0820Dec12
public import Q13NineTicket0825Dec12
public import Q13NineTicket0829Dec12
public import Q13NineTicket0831Dec12
public import Q13NineTicket0836Dec12
public import Q13NineTicket0837Dec12
public import Q13NineTicket0845Dec12
public import Q13NineTicket0853Dec12
public import Q13NineTicket0856Dec12
public import Q13NineTicket0857Dec12
public import Q13NineTicket0859Dec12
public import Q13NineTicket0864Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0803 : Issued [1720782,1720814,1721838,673263,1196495,1196527,1197551,1720783] :=
  attach a0803 (attach a0804 (attach a0805 (attach a0806 (attach a0807 (attach a0808 (attach a0809 (attach a0810 (empty))))))))
theorem batch0811 : Issued [1720815,1721839,150759,526535] :=
  attach a0811 (attach a0812 (attach a0813 (attach a0814 (empty))))
theorem batch0815 : Issued [526567,527591,543975,675047] :=
  attach a0815 (attach a0816 (attach a0817 (attach a0818 (empty))))
theorem batch0819 : Issued [1575111] :=
  attach a0819 (empty)
theorem batch0820 : Issued [1575143,1576167,1592551,1723623,526568] :=
  attach a0820 (attach a0821 (attach a0822 (attach a0823 (attach a0824 (empty)))))
theorem batch0825 : Issued [527592,543976,675048,1050824] :=
  attach a0825 (attach a0826 (attach a0827 (attach a0828 (empty))))
theorem batch0829 : Issued [1050856,1051848] :=
  attach a0829 (attach a0830 (empty))
theorem batch0831 : Issued [1051880,1068232,1068264,1199304,1199336] :=
  attach a0831 (attach a0832 (attach a0833 (attach a0834 (attach a0835 (empty)))))
theorem batch0836 : Issued [1575144] :=
  attach a0836 (empty)
theorem batch0837 : Issued [1576168,1592552,1723624,542953,543977,673993,674025,675017] :=
  attach a0837 (attach a0838 (attach a0839 (attach a0840 (attach a0841 (attach a0842 (attach a0843 (attach a0844 (empty))))))))
theorem batch0845 : Issued [675049,1051849,1051881,1067209,1067241,1068233,1068265,1198281] :=
  attach a0845 (attach a0846 (attach a0847 (attach a0848 (attach a0849 (attach a0850 (attach a0851 (attach a0852 (empty))))))))
theorem batch0853 : Issued [1198313,1199305,1199337] :=
  attach a0853 (attach a0854 (attach a0855 (empty)))
theorem batch0856 : Issued [1575113] :=
  attach a0856 (empty)
theorem batch0857 : Issued [1575145,1576137] :=
  attach a0857 (attach a0858 (empty))
theorem batch0859 : Issued [1576169,1591497,1591529,1592521,1592553] :=
  attach a0859 (attach a0860 (attach a0861 (attach a0862 (attach a0863 (empty)))))
theorem batch0864 : Issued [1722569,1722601,1723593,1723625,543979,658635,658667,675019] :=
  attach a0864 (attach a0865 (attach a0866 (attach a0867 (attach a0868 (attach a0869 (attach a0870 (attach a0871 (empty))))))))
theorem segment09 : Issued [1720782,1720814,1721838,673263,1196495,1196527,1197551,1720783,1720815,1721839,150759,526535,526567,527591,543975,675047,1575111,1575143,1576167,1592551,1723623,526568,527592,543976,675048,1050824,1050856,1051848,1051880,1068232,1068264,1199304,1199336,1575144,1576168,1592552,1723624,542953,543977,673993,674025,675017,675049,1051849,1051881,1067209,1067241,1068233,1068265,1198281,1198313,1199305,1199337,1575113,1575145,1576137,1576169,1591497,1591529,1592521,1592553,1722569,1722601,1723593,1723625,543979,658635,658667,675019] :=
  chain (chain (chain (chain (batch0803) (batch0811)) (chain (batch0815) (batch0819))) (chain (chain (batch0820) (batch0825)) (chain (batch0829) (batch0831)))) (chain (chain (chain (batch0836) (batch0837)) (chain (batch0845) (batch0853))) (chain (chain (batch0856) (batch0857)) (chain (batch0859) (batch0864))))
#print axioms segment09
end Formal384b.Q13NineWord
