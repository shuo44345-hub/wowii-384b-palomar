module

public import Q13NineLedgerDec12
public import Q13NineTicket0872Dec12
public import Q13NineTicket0879Dec12
public import Q13NineTicket0880Dec12
public import Q13NineTicket0886Dec12
public import Q13NineTicket0894Dec12
public import Q13NineTicket0895Dec12
public import Q13NineTicket0896Dec12
public import Q13NineTicket0904Dec12
public import Q13NineTicket0912Dec12
public import Q13NineTicket0919Dec12
public import Q13NineTicket0920Dec12
public import Q13NineTicket0921Dec12
public import Q13NineTicket0925Dec12
public import Q13NineTicket0929Dec12
public import Q13NineTicket0936Dec12
public import Q13NineTicket0944Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0872 : Issued [675051,1068235,1068267,1182923,1182955,1199307,1199339] :=
  attach a0872 (attach a0873 (attach a0874 (attach a0875 (attach a0876 (attach a0877 (attach a0878 (empty)))))))
theorem batch0879 : Issued [1575115] :=
  attach a0879 (empty)
theorem batch0880 : Issued [1575147,1576139,1576171,1592523,1592555,1706187] :=
  attach a0880 (attach a0881 (attach a0882 (attach a0883 (attach a0884 (attach a0885 (empty))))))
theorem batch0886 : Issued [1706219,1707211,1707243,1723595,1723627,675023,675055,1199311] :=
  attach a0886 (attach a0887 (attach a0888 (attach a0889 (attach a0890 (attach a0891 (attach a0892 (attach a0893 (empty))))))))
theorem batch0894 : Issued [1199343] :=
  attach a0894 (empty)
theorem batch0895 : Issued [1575119] :=
  attach a0895 (empty)
theorem batch0896 : Issued [1575151,1576143,1576175,1592527,1592559,1723599,1723631,675087] :=
  attach a0896 (attach a0897 (attach a0898 (attach a0899 (attach a0900 (attach a0901 (attach a0902 (attach a0903 (empty))))))))
theorem batch0904 : Issued [675119,1050895,1050927,1051919,1051951,1068303,1068335,1198351] :=
  attach a0904 (attach a0905 (attach a0906 (attach a0907 (attach a0908 (attach a0909 (attach a0910 (attach a0911 (empty))))))))
theorem batch0912 : Issued [1198383,1199375,1199407,1723663,1723695,1575185,1575217] :=
  attach a0912 (attach a0913 (attach a0914 (attach a0915 (attach a0916 (attach a0917 (attach a0918 (empty)))))))
theorem batch0919 : Issued [1576241] :=
  attach a0919 (empty)
theorem batch0920 : Issued [1591569] :=
  attach a0920 (empty)
theorem batch0921 : Issued [1591601,1592625,1182995,1183027] :=
  attach a0921 (attach a0922 (attach a0923 (attach a0924 (empty))))
theorem batch0925 : Issued [1198355,1198387,1199379,1199411] :=
  attach a0925 (attach a0926 (attach a0927 (attach a0928 (empty))))
theorem batch0929 : Issued [1198358,1198390,1199382,1199414,1199383,1199415,675180] :=
  attach a0929 (attach a0930 (attach a0931 (attach a0932 (attach a0933 (attach a0934 (attach a0935 (empty)))))))
theorem batch0936 : Issued [1068364,1068396,1198444,1199468,1723756,674125,674157,675181] :=
  attach a0936 (attach a0937 (attach a0938 (attach a0939 (attach a0940 (attach a0941 (attach a0942 (attach a0943 (empty))))))))
theorem batch0944 : Issued [1068365,1068397,1198413,1198445,1199469] :=
  attach a0944 (attach a0945 (attach a0946 (attach a0947 (attach a0948 (empty)))))
theorem segment10 : Issued [675051,1068235,1068267,1182923,1182955,1199307,1199339,1575115,1575147,1576139,1576171,1592523,1592555,1706187,1706219,1707211,1707243,1723595,1723627,675023,675055,1199311,1199343,1575119,1575151,1576143,1576175,1592527,1592559,1723599,1723631,675087,675119,1050895,1050927,1051919,1051951,1068303,1068335,1198351,1198383,1199375,1199407,1723663,1723695,1575185,1575217,1576241,1591569,1591601,1592625,1182995,1183027,1198355,1198387,1199379,1199411,1198358,1198390,1199382,1199414,1199383,1199415,675180,1068364,1068396,1198444,1199468,1723756,674125,674157,675181,1068365,1068397,1198413,1198445,1199469] :=
  chain (chain (chain (chain (batch0872) (batch0879)) (chain (batch0880) (batch0886))) (chain (chain (batch0894) (batch0895)) (chain (batch0896) (batch0904)))) (chain (chain (chain (batch0912) (batch0919)) (chain (batch0920) (batch0921))) (chain (chain (batch0925) (batch0929)) (chain (batch0936) (batch0944))))
#print axioms segment10
end Formal384b.Q13NineWord
