module

public import Q13NineLedgerDec12
public import Q13NineTicket0949Dec12
public import Q13NineTicket0956Dec12
public import Q13NineTicket0964Dec12
public import Q13NineTicket0972Dec12
public import Q13NineTicket0980Dec12
public import Q13NineTicket0988Dec12
public import Q13NineTicket0994Dec12
public import Q13NineTicket1002Dec12
public import Q13NineTicket1010Dec12
public import Q13NineTicket1018Dec12
public import Q13NineTicket1026Dec12
public import Q13NineTicket1034Dec12
public import Q13NineTicket1042Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0949 : Issued [1575245,1575277,1576301,1591629,1591661,1592653,1592685] :=
  attach a0949 (attach a0950 (attach a0951 (attach a0952 (attach a0953 (attach a0954 (attach a0955 (empty)))))))
theorem batch0956 : Issued [1722701,1722733,1723757,675151,675183,1068367,1068399,1182031] :=
  attach a0956 (attach a0957 (attach a0958 (attach a0959 (attach a0960 (attach a0961 (attach a0962 (attach a0963 (empty))))))))
theorem batch0964 : Issued [1182063,1183055,1183087,1198415,1198447,1199439,1199471,1706319] :=
  attach a0964 (attach a0965 (attach a0966 (attach a0967 (attach a0968 (attach a0969 (attach a0970 (attach a0971 (empty))))))))
theorem batch0972 : Issued [1706351,1707343,1707375,1723727,1723759,1198422,1198454,1199446] :=
  attach a0972 (attach a0973 (attach a0974 (attach a0975 (attach a0976 (attach a0977 (attach a0978 (attach a0979 (empty))))))))
theorem batch0980 : Issued [1199478,1199447,1199479,674286,675310,1198542,1198574,1199598] :=
  attach a0980 (attach a0981 (attach a0982 (attach a0983 (attach a0984 (attach a0985 (attach a0986 (attach a0987 (empty))))))))
theorem batch0988 : Issued [1575374,1575406,1576430,1591758,1591790,1592814] :=
  attach a0988 (attach a0989 (attach a0990 (attach a0991 (attach a0992 (attach a0993 (empty))))))
theorem batch0994 : Issued [1722830,1722862,1723886,675311,1198543,1198575,1199599,1575375] :=
  attach a0994 (attach a0995 (attach a0996 (attach a0997 (attach a0998 (attach a0999 (attach a1000 (attach a1001 (empty))))))))
theorem batch1002 : Issued [1575407,1576431,1591759,1591791,1592815,1722831,1722863,1723887] :=
  attach a1002 (attach a1003 (attach a1004 (attach a1005 (attach a1006 (attach a1007 (attach a1008 (attach a1009 (empty))))))))
theorem batch1010 : Issued [1576760,1593144,1576761,1592121,1593145,1593146,1593115,1593147] :=
  attach a1010 (attach a1011 (attach a1012 (attach a1013 (attach a1014 (attach a1015 (attach a1016 (attach a1017 (empty))))))))
theorem batch1018 : Issued [1593210,1593211,679311,679343,1187215,1187247,1203599,1203631] :=
  attach a1018 (attach a1019 (attach a1020 (attach a1021 (attach a1022 (attach a1023 (attach a1024 (attach a1025 (empty))))))))
theorem batch1026 : Issued [1727887,1727919,679407,1186255,1186287,1187311,1203695,1710543] :=
  attach a1026 (attach a1027 (attach a1028 (attach a1029 (attach a1030 (attach a1031 (attach a1032 (attach a1033 (empty))))))))
theorem batch1034 : Issued [1710575,1711599,1727983,712175,1087951,1087983,1089007,1105391] :=
  attach a1034 (attach a1035 (attach a1036 (attach a1037 (attach a1038 (attach a1039 (attach a1040 (attach a1041 (empty))))))))
theorem batch1042 : Issued [1236463,1760751] :=
  attach a1042 (attach a1043 (empty))
theorem segment11 : Issued [1575245,1575277,1576301,1591629,1591661,1592653,1592685,1722701,1722733,1723757,675151,675183,1068367,1068399,1182031,1182063,1183055,1183087,1198415,1198447,1199439,1199471,1706319,1706351,1707343,1707375,1723727,1723759,1198422,1198454,1199446,1199478,1199447,1199479,674286,675310,1198542,1198574,1199598,1575374,1575406,1576430,1591758,1591790,1592814,1722830,1722862,1723886,675311,1198543,1198575,1199599,1575375,1575407,1576431,1591759,1591791,1592815,1722831,1722863,1723887,1576760,1593144,1576761,1592121,1593145,1593146,1593115,1593147,1593210,1593211,679311,679343,1187215,1187247,1203599,1203631,1727887,1727919,679407,1186255,1186287,1187311,1203695,1710543,1710575,1711599,1727983,712175,1087951,1087983,1089007,1105391,1236463,1760751] :=
  chain (chain (chain (batch0949) (chain (batch0956) (batch0964))) (chain (batch0972) (chain (batch0980) (batch0988)))) (chain (chain (batch0994) (chain (batch1002) (batch1010))) (chain (chain (batch1018) (batch1026)) (chain (batch1034) (batch1042))))
#print axioms segment11
end Formal384b.Q13NineWord
