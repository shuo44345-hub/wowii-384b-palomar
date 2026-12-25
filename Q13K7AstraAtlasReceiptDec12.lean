module

public import Q13K7AstraReceiptSpineDec12
public import Q13K7AstraA1F000Dec12
public import Q13K7AstraA2F000Dec12
public import Q13K7AstraA3F000Dec12
public import Q13K7AstraA4F000Dec12
public import Q13K7AstraA5F000Dec12
public import Q13K7AstraA5F004Dec12
public import Q13K7AstraA5F008Dec12
public import Q13K7AstraA6F000Dec12
public import Q13K7AstraA6F004Dec12
public import Q13K7AstraA6F008Dec12
public import Q13K7AstraA6F012Dec12
public import Q13K7AstraA6F016Dec12
public import Q13K7AstraA6F020Dec12
public import Q13K7AstraA6F024Dec12
public import Q13K7AstraA6F028Dec12
public import Q13K7AstraA6F032Dec12
public import Q13K7AstraA7F000Dec12
public import Q13K7AstraA7F001Dec12
public import Q13K7AstraA7F005Dec12
public import Q13K7AstraA7F009Dec12
public import Q13K7AstraA7F013Dec12
public import Q13K7AstraA7F017Dec12
public import Q13K7AstraA7F021Dec12
public import Q13K7AstraA7F025Dec12
public import Q13K7AstraA7F029Dec12
public import Q13K7AstraA7F031Dec12
public import Q13K7AstraA7F032Dec12
public import Q13K7AstraA7F036Dec12
public import Q13K7AstraA7F040Dec12
public import Q13K7AstraA7F044Dec12
public import Q13K7AstraA7F048Dec12
public import Q13K7AstraA7F052Dec12
public import Q13K7AstraA7F056Dec12
public import Q13K7AstraA7F060Dec12
public import Q13K7AstraA7F064Dec12
public import Q13K7AstraA7F068Dec12
public import Q13K7AstraA7F072Dec12
public import Q13K7AstraA7F076Dec12
public import Q13K7AstraA7F080Dec12
public import Q13K7AstraA7F084Dec12
public import Q13K7AstraA7F088Dec12
public import Q13K7AstraA7F092Dec12
public import Q13K7AstraA7F096Dec12
public import Q13K7AstraA7F100Dec12
public import Q13K7AstraA7F104Dec12
public import Q13K7AstraA7F108Dec12
public import Q13K7AstraA7F112Dec12
public import Q13K7AstraA7F116Dec12
public import Q13K7AstraA7F120Dec12
public import Q13K7AstraA7F124Dec12
public import Q13K7AstraA7F128Dec12
public import Q13K7AstraA7F132Dec12
public import Q13K7AstraA7F136Dec12
public import Q13K7AstraA7F140Dec12
public import Q13K7AstraA7F144Dec12
public import Q13K7AstraA7F148Dec12
public import Q13K7AstraA7F152Dec12

@[expose] public section
namespace Formal384b.K7Integrated
open K7ImportedRows K7AssemblyData
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

theorem savedStage1 : JobsOK 0 cat1 jobs1 :=
  addJob pass_n1_old0 (noJobs 0 cat1)
#print axioms savedStage1

theorem savedStage2 : JobsOK 1 cat2 jobs2 :=
  addJob pass_n2_old0 (noJobs 1 cat2)
#print axioms savedStage2

theorem savedStage3 : JobsOK 2 cat3 jobs3 :=
  addJob pass_n3_old0 (
  addJob pass_n3_old1 (noJobs 2 cat3))
#print axioms savedStage3

theorem savedStage4 : JobsOK 3 cat4 jobs4 :=
  addJob pass_n4_old0 (
  addJob pass_n4_old1 (
  addJob pass_n4_old2 (
  addJob pass_n4_old3 (noJobs 3 cat4))))
#print axioms savedStage4

theorem savedStage5 : JobsOK 4 cat5 jobs5 :=
  addJob pass_n5_old0 (
  addJob pass_n5_old1 (
  addJob pass_n5_old2 (
  addJob pass_n5_old3 (
  addJob pass_n5_old4 (
  addJob pass_n5_old5 (
  addJob pass_n5_old6 (
  addJob pass_n5_old7 (
  addJob pass_n5_old8 (
  addJob pass_n5_old9 (
  addJob pass_n5_old10 (noJobs 4 cat5)))))))))))
#print axioms savedStage5

theorem savedStage6 : JobsOK 5 cat6 jobs6 :=
  addJob pass_n6_old0 (
  addJob pass_n6_old1 (
  addJob pass_n6_old2 (
  addJob pass_n6_old3 (
  addJob pass_n6_old4 (
  addJob pass_n6_old5 (
  addJob pass_n6_old6 (
  addJob pass_n6_old7 (
  addJob pass_n6_old8 (
  addJob pass_n6_old9 (
  addJob pass_n6_old10 (
  addJob pass_n6_old11 (
  addJob pass_n6_old12 (
  addJob pass_n6_old13 (
  addJob pass_n6_old14 (
  addJob pass_n6_old15 (
  addJob pass_n6_old16 (
  addJob pass_n6_old17 (
  addJob pass_n6_old18 (
  addJob pass_n6_old19 (
  addJob pass_n6_old20 (
  addJob pass_n6_old21 (
  addJob pass_n6_old22 (
  addJob pass_n6_old23 (
  addJob pass_n6_old24 (
  addJob pass_n6_old25 (
  addJob pass_n6_old26 (
  addJob pass_n6_old27 (
  addJob pass_n6_old28 (
  addJob pass_n6_old29 (
  addJob pass_n6_old30 (
  addJob pass_n6_old31 (
  addJob pass_n6_old32 (
  addJob pass_n6_old33 (noJobs 5 cat6))))))))))))))))))))))))))))))))))
#print axioms savedStage6

theorem savedStage7A : JobsOK 6 cat7 jobs7A :=
  addJob pass_n7_old0 (
  addJob pass_n7_old1 (
  addJob pass_n7_old2 (
  addJob pass_n7_old3 (
  addJob pass_n7_old4 (
  addJob pass_n7_old5 (
  addJob pass_n7_old6 (
  addJob pass_n7_old7 (
  addJob pass_n7_old8 (
  addJob pass_n7_old9 (
  addJob pass_n7_old10 (
  addJob pass_n7_old11 (
  addJob pass_n7_old12 (
  addJob pass_n7_old13 (
  addJob pass_n7_old14 (
  addJob pass_n7_old15 (
  addJob pass_n7_old16 (
  addJob pass_n7_old17 (
  addJob pass_n7_old18 (
  addJob pass_n7_old19 (
  addJob pass_n7_old20 (
  addJob pass_n7_old21 (
  addJob pass_n7_old22 (
  addJob pass_n7_old23 (
  addJob pass_n7_old24 (
  addJob pass_n7_old25 (
  addJob pass_n7_old26 (
  addJob pass_n7_old27 (
  addJob pass_n7_old28 (
  addJob pass_n7_old29 (
  addJob pass_n7_old30 (
  addJob pass_n7_old31 (
  addJob pass_n7_old32 (
  addJob pass_n7_old33 (
  addJob pass_n7_old34 (
  addJob pass_n7_old35 (
  addJob pass_n7_old36 (
  addJob pass_n7_old37 (
  addJob pass_n7_old38 (
  addJob pass_n7_old39 (
  addJob pass_n7_old40 (
  addJob pass_n7_old41 (
  addJob pass_n7_old42 (
  addJob pass_n7_old43 (
  addJob pass_n7_old44 (
  addJob pass_n7_old45 (
  addJob pass_n7_old46 (
  addJob pass_n7_old47 (
  addJob pass_n7_old48 (
  addJob pass_n7_old49 (
  addJob pass_n7_old50 (
  addJob pass_n7_old51 (
  addJob pass_n7_old52 (
  addJob pass_n7_old53 (
  addJob pass_n7_old54 (
  addJob pass_n7_old55 (
  addJob pass_n7_old56 (
  addJob pass_n7_old57 (
  addJob pass_n7_old58 (
  addJob pass_n7_old59 (
  addJob pass_n7_old60 (
  addJob pass_n7_old61 (
  addJob pass_n7_old62 (
  addJob pass_n7_old63 (
  addJob pass_n7_old64 (
  addJob pass_n7_old65 (
  addJob pass_n7_old66 (
  addJob pass_n7_old67 (
  addJob pass_n7_old68 (
  addJob pass_n7_old69 (
  addJob pass_n7_old70 (
  addJob pass_n7_old71 (
  addJob pass_n7_old72 (
  addJob pass_n7_old73 (
  addJob pass_n7_old74 (
  addJob pass_n7_old75 (
  addJob pass_n7_old76 (
  addJob pass_n7_old77 (noJobs 6 cat7))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms savedStage7A

theorem savedStage7B : JobsOK 6 cat7 jobs7B :=
  addJob pass_n7_old78 (
  addJob pass_n7_old79 (
  addJob pass_n7_old80 (
  addJob pass_n7_old81 (
  addJob pass_n7_old82 (
  addJob pass_n7_old83 (
  addJob pass_n7_old84 (
  addJob pass_n7_old85 (
  addJob pass_n7_old86 (
  addJob pass_n7_old87 (
  addJob pass_n7_old88 (
  addJob pass_n7_old89 (
  addJob pass_n7_old90 (
  addJob pass_n7_old91 (
  addJob pass_n7_old92 (
  addJob pass_n7_old93 (
  addJob pass_n7_old94 (
  addJob pass_n7_old95 (
  addJob pass_n7_old96 (
  addJob pass_n7_old97 (
  addJob pass_n7_old98 (
  addJob pass_n7_old99 (
  addJob pass_n7_old100 (
  addJob pass_n7_old101 (
  addJob pass_n7_old102 (
  addJob pass_n7_old103 (
  addJob pass_n7_old104 (
  addJob pass_n7_old105 (
  addJob pass_n7_old106 (
  addJob pass_n7_old107 (
  addJob pass_n7_old108 (
  addJob pass_n7_old109 (
  addJob pass_n7_old110 (
  addJob pass_n7_old111 (
  addJob pass_n7_old112 (
  addJob pass_n7_old113 (
  addJob pass_n7_old114 (
  addJob pass_n7_old115 (
  addJob pass_n7_old116 (
  addJob pass_n7_old117 (
  addJob pass_n7_old118 (
  addJob pass_n7_old119 (
  addJob pass_n7_old120 (
  addJob pass_n7_old121 (
  addJob pass_n7_old122 (
  addJob pass_n7_old123 (
  addJob pass_n7_old124 (
  addJob pass_n7_old125 (
  addJob pass_n7_old126 (
  addJob pass_n7_old127 (
  addJob pass_n7_old128 (
  addJob pass_n7_old129 (
  addJob pass_n7_old130 (
  addJob pass_n7_old131 (
  addJob pass_n7_old132 (
  addJob pass_n7_old133 (
  addJob pass_n7_old134 (
  addJob pass_n7_old135 (
  addJob pass_n7_old136 (
  addJob pass_n7_old137 (
  addJob pass_n7_old138 (
  addJob pass_n7_old139 (
  addJob pass_n7_old140 (
  addJob pass_n7_old141 (
  addJob pass_n7_old142 (
  addJob pass_n7_old143 (
  addJob pass_n7_old144 (
  addJob pass_n7_old145 (
  addJob pass_n7_old146 (
  addJob pass_n7_old147 (
  addJob pass_n7_old148 (
  addJob pass_n7_old149 (
  addJob pass_n7_old150 (
  addJob pass_n7_old151 (
  addJob pass_n7_old152 (
  addJob pass_n7_old153 (
  addJob pass_n7_old154 (
  addJob pass_n7_old155 (noJobs 6 cat7))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms savedStage7B

theorem allAtlasFacts : AtlasFacts :=
  ⟨savedStage1, savedStage2, savedStage3, savedStage4, savedStage5, savedStage6, savedStage7A, savedStage7B⟩
#print axioms allAtlasFacts
end Formal384b.K7Integrated
