module

public import Q13NineLedgerDec12
public import Q13NineTicket0708Dec12
public import Q13NineTicket0716Dec12
public import Q13NineTicket0724Dec12
public import Q13NineTicket0725Dec12
public import Q13NineTicket0728Dec12
public import Q13NineTicket0732Dec12
public import Q13NineTicket0736Dec12
public import Q13NineTicket0744Dec12
public import Q13NineTicket0752Dec12
public import Q13NineTicket0760Dec12
public import Q13NineTicket0763Dec12
public import Q13NineTicket0764Dec12
public import Q13NineTicket0771Dec12
public import Q13NineTicket0779Dec12
public import Q13NineTicket0787Dec12
public import Q13NineTicket0795Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0708 : Issued [1574119,1589447,1589479,1590503,1720519,1720551,1721575,655562] :=
  attach a0708 (attach a0709 (attach a0710 (attach a0711 (attach a0712 (attach a0713 (attach a0714 (attach a0715 (empty))))))))
theorem batch0716 : Issued [655594,656618,671946,671978,673002,1065162,1065194,1066218] :=
  attach a0716 (attach a0717 (attach a0718 (attach a0719 (attach a0720 (attach a0721 (attach a0722 (attach a0723 (empty))))))))
theorem batch0724 : Issued [1179850] :=
  attach a0724 (empty)
theorem batch0725 : Issued [1179882,1180874,1180906] :=
  attach a0725 (attach a0726 (attach a0727 (empty)))
theorem batch0728 : Issued [1196234,1196266,1197258,1197290] :=
  attach a0728 (attach a0729 (attach a0730 (attach a0731 (empty))))
theorem batch0732 : Issued [1704138,1704170,1705194,1720522] :=
  attach a0732 (attach a0733 (attach a0734 (attach a0735 (empty))))
theorem batch0736 : Issued [1720554,1721578,656619,671947,671979,673003,1066219,1180875] :=
  attach a0736 (attach a0737 (attach a0738 (attach a0739 (attach a0740 (attach a0741 (attach a0742 (attach a0743 (empty))))))))
theorem batch0744 : Issued [1180907,1196235,1196267,1197259,1197291,1704139,1704171,1705195] :=
  attach a0744 (attach a0745 (attach a0746 (attach a0747 (attach a0748 (attach a0749 (attach a0750 (attach a0751 (empty))))))))
theorem batch0752 : Issued [1720523,1720555,1721579,671950,671982,672974,673006,1196238] :=
  attach a0752 (attach a0753 (attach a0754 (attach a0755 (attach a0756 (attach a0757 (attach a0758 (attach a0759 (empty))))))))
theorem batch0760 : Issued [1196270,1197262,1197294] :=
  attach a0760 (attach a0761 (attach a0762 (empty)))
theorem batch0763 : Issued [1573070] :=
  attach a0763 (empty)
theorem batch0764 : Issued [1573102,1574094,1574126,1589454,1589486,1590478,1590510] :=
  attach a0764 (attach a0765 (attach a0766 (attach a0767 (attach a0768 (attach a0769 (attach a0770 (empty)))))))
theorem batch0771 : Issued [1720526,1720558,1721550,1721582,672975,673007,1197263,1197295] :=
  attach a0771 (attach a0772 (attach a0773 (attach a0774 (attach a0775 (attach a0776 (attach a0777 (attach a0778 (empty))))))))
theorem batch0779 : Issued [1573071,1573103,1574095,1574127,1589455,1589487,1590479,1590511] :=
  attach a0779 (attach a0780 (attach a0781 (attach a0782 (attach a0783 (attach a0784 (attach a0785 (attach a0786 (empty))))))))
theorem batch0787 : Issued [1720527,1720559,1721551,1721583,1589466,1589498,1590490,1590522] :=
  attach a0787 (attach a0788 (attach a0789 (attach a0790 (attach a0791 (attach a0792 (attach a0793 (attach a0794 (empty))))))))
theorem batch0795 : Issued [1590491,1590523,672206,672238,673262,1196494,1196526,1197550] :=
  attach a0795 (attach a0796 (attach a0797 (attach a0798 (attach a0799 (attach a0800 (attach a0801 (attach a0802 (empty))))))))
theorem segment08 : Issued [1574119,1589447,1589479,1590503,1720519,1720551,1721575,655562,655594,656618,671946,671978,673002,1065162,1065194,1066218,1179850,1179882,1180874,1180906,1196234,1196266,1197258,1197290,1704138,1704170,1705194,1720522,1720554,1721578,656619,671947,671979,673003,1066219,1180875,1180907,1196235,1196267,1197259,1197291,1704139,1704171,1705195,1720523,1720555,1721579,671950,671982,672974,673006,1196238,1196270,1197262,1197294,1573070,1573102,1574094,1574126,1589454,1589486,1590478,1590510,1720526,1720558,1721550,1721582,672975,673007,1197263,1197295,1573071,1573103,1574095,1574127,1589455,1589487,1590479,1590511,1720527,1720559,1721551,1721583,1589466,1589498,1590490,1590522,1590491,1590523,672206,672238,673262,1196494,1196526,1197550] :=
  chain (chain (chain (chain (batch0708) (batch0716)) (chain (batch0724) (batch0725))) (chain (chain (batch0728) (batch0732)) (chain (batch0736) (batch0744)))) (chain (chain (chain (batch0752) (batch0760)) (chain (batch0763) (batch0764))) (chain (chain (batch0771) (batch0779)) (chain (batch0787) (batch0795))))
#print axioms segment08
end Formal384b.Q13NineWord
