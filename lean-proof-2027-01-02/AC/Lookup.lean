import Page00
import Page01
import Page02
import Page03
import Page04
import Page05
import Page06
import Page07
import Page08
import Page09
import Page10
import Page11
namespace AC
open A18
def pages : List (List Code) := [page00, page01, page02, page03, page04, page05, page06, page07, page08, page09, page10, page11, page12, page13, page14, page15, page16, page17, page18, page19, page20, page21, page22, page23, page24, page25, page26, page27, page28, page29, page30, page31, page32, page33, page34, page35, page36, page37, page38, page39, page40, page41, page42, page43, page44, page45, page46, page47, page48, page49, page50, page51, page52, page53, page54, page55, page56, page57, page58, page59, page60, page61, page62, page63, page64, page65, page66, page67, page68, page69, page70, page71, page72, page73, page74, page75, page76, page77, page78, page79, page80, page81, page82, page83, page84, page85, page86, page87, page88, page89, page90, page91]
def backup : Code := [585, 674, 788, 4241, 5132, 6210, 8458, 9249, 10372, 16484, 17426, 18689, 37152, 41040, 49288]
def fetch (i : Nat) : Code :=
  (pages[i/96]?.getD [backup])[i%96]?.getD backup
example : fetch 0 = backup := by decide +kernel
example : fetch 8832 = backup := by decide +kernel
end AC
