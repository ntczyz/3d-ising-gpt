import Lean

namespace Degree48
-- Fixed-width coefficient lists, constant term first. All arithmetic is
-- modulo 41 and the monic degree-48 polynomial x^48 + low.
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def low : List Nat := [8, 23, 1, 21, 37, 26, 25, 40, 38, 36, 36, 24, 8, 6, 8, 11, 7, 4, 15, 12, 22, 18, 17, 40, 4, 20, 20, 0, 31, 18, 13, 1, 3, 31, 31, 23, 37, 1, 25, 29, 35, 20, 31, 38, 22, 30, 34, 23]
def zeroP := List.replicate 48 0
def oneP := 1 :: List.replicate 47 0
def xP := 0 :: 1 :: List.replicate 46 0
def addScaled (u v : List Nat) (a : Nat) :=
  List.zipWith (fun t s => (t+a*s)%41) u v

def timesX (v : List Nat) :=
  let top := v.getD 47 0
  addScaled (0 :: v.take 47) low (41-top)

def steps {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => steps f n (f a)

-- Column j is x^(41*j) modulo g; linearity implements Frobenius.
private def col0 : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def col1 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private theorem shift1 : steps timesX 41 col0 = col1 := by decide
private def col2 : List Nat := [32, 39, 2, 40, 17, 24, 14, 27, 40, 24, 6, 27, 0, 35, 38, 36, 8, 10, 6, 13, 17, 30, 3, 8, 24, 32, 13, 15, 23, 20, 31, 30, 4, 6, 27, 10, 7, 25, 32, 40, 28, 34, 22, 24, 26, 29, 31, 38]
private theorem shift2 : steps timesX 41 col1 = col2 := by decide
private def col3 : List Nat := [10, 21, 18, 28, 23, 33, 16, 5, 38, 6, 37, 37, 29, 37, 5, 36, 9, 8, 1, 40, 5, 3, 24, 20, 3, 29, 11, 36, 11, 18, 26, 33, 39, 33, 7, 40, 7, 27, 38, 35, 33, 27, 37, 17, 30, 5, 35, 23]
private theorem shift3 : steps timesX 41 col2 = col3 := by decide
private def col4 : List Nat := [7, 14, 24, 5, 21, 0, 11, 5, 0, 27, 32, 13, 2, 4, 0, 38, 10, 3, 22, 32, 25, 38, 34, 13, 14, 8, 12, 14, 5, 17, 14, 21, 25, 33, 16, 2, 30, 27, 5, 23, 23, 6, 20, 11, 9, 12, 1, 15]
private theorem shift4 : steps timesX 41 col3 = col4 := by decide
private def col5 : List Nat := [22, 13, 35, 13, 39, 27, 36, 31, 36, 32, 18, 35, 1, 9, 3, 11, 12, 31, 22, 27, 37, 27, 5, 20, 20, 22, 17, 24, 36, 25, 14, 12, 32, 31, 28, 26, 17, 6, 27, 10, 4, 22, 30, 2, 38, 4, 0, 12]
private theorem shift5 : steps timesX 41 col4 = col5 := by decide
private def col6 : List Nat := [31, 21, 10, 19, 24, 34, 22, 28, 8, 9, 12, 25, 19, 4, 17, 21, 32, 8, 8, 38, 38, 20, 24, 4, 37, 25, 21, 33, 12, 20, 7, 10, 40, 36, 20, 4, 21, 32, 26, 2, 26, 35, 31, 26, 36, 4, 19, 38]
private theorem shift6 : steps timesX 41 col5 = col6 := by decide
private def col7 : List Nat := [0, 9, 17, 31, 34, 40, 26, 30, 27, 34, 17, 4, 25, 21, 34, 16, 7, 39, 31, 2, 16, 4, 27, 26, 8, 39, 20, 7, 27, 1, 24, 0, 40, 33, 31, 28, 25, 3, 22, 33, 6, 26, 40, 19, 34, 16, 21, 8]
private theorem shift7 : steps timesX 41 col6 = col7 := by decide
private def col8 : List Nat := [29, 1, 27, 16, 3, 40, 25, 31, 35, 23, 4, 20, 28, 20, 35, 33, 26, 29, 21, 2, 39, 34, 7, 35, 21, 18, 34, 1, 8, 33, 30, 7, 34, 23, 7, 20, 35, 24, 26, 23, 14, 27, 26, 22, 39, 6, 16, 20]
private theorem shift8 : steps timesX 41 col7 = col8 := by decide
private def col9 : List Nat := [23, 5, 21, 19, 16, 28, 17, 22, 36, 17, 16, 40, 16, 15, 0, 15, 9, 37, 0, 13, 10, 24, 18, 13, 33, 28, 37, 1, 33, 39, 4, 10, 4, 31, 12, 36, 15, 25, 2, 32, 10, 29, 34, 18, 19, 0, 12, 29]
private theorem shift9 : steps timesX 41 col8 = col9 := by decide
private def col10 : List Nat := [6, 19, 13, 15, 7, 8, 5, 31, 16, 17, 36, 30, 22, 4, 11, 13, 34, 20, 25, 32, 16, 24, 13, 18, 7, 3, 18, 18, 36, 13, 29, 25, 39, 29, 17, 20, 39, 40, 33, 38, 19, 33, 15, 2, 31, 1, 25, 35]
private theorem shift10 : steps timesX 41 col9 = col10 := by decide
private def col11 : List Nat := [38, 2, 22, 18, 40, 15, 28, 18, 7, 6, 32, 27, 22, 25, 12, 23, 30, 12, 20, 23, 23, 10, 22, 34, 14, 34, 4, 12, 33, 3, 15, 26, 2, 35, 40, 38, 28, 20, 11, 20, 6, 18, 16, 20, 29, 39, 20, 1]
private theorem shift11 : steps timesX 41 col10 = col11 := by decide
private def col12 : List Nat := [26, 4, 8, 30, 36, 31, 11, 14, 12, 1, 11, 13, 27, 22, 20, 36, 20, 6, 2, 29, 31, 14, 8, 15, 16, 9, 23, 24, 36, 2, 23, 20, 35, 8, 14, 38, 29, 8, 36, 40, 7, 15, 22, 1, 18, 34, 13, 22]
private theorem shift12 : steps timesX 41 col11 = col12 := by decide
private def col13 : List Nat := [19, 13, 13, 17, 37, 28, 11, 31, 40, 20, 32, 13, 10, 20, 20, 20, 13, 24, 13, 18, 29, 7, 7, 8, 36, 35, 13, 3, 17, 2, 6, 36, 7, 2, 7, 20, 19, 28, 16, 10, 40, 7, 7, 15, 32, 11, 8, 32]
private theorem shift13 : steps timesX 41 col12 = col13 := by decide
private def col14 : List Nat := [14, 1, 10, 33, 11, 15, 31, 32, 11, 20, 9, 18, 6, 9, 31, 34, 10, 8, 38, 34, 17, 23, 28, 24, 21, 7, 13, 28, 4, 35, 25, 1, 29, 23, 31, 2, 8, 39, 19, 25, 36, 12, 10, 7, 5, 2, 22, 23]
private theorem shift14 : steps timesX 41 col13 = col14 := by decide
private def col15 : List Nat := [16, 9, 13, 20, 20, 17, 11, 11, 18, 36, 38, 31, 18, 14, 40, 39, 13, 6, 35, 29, 7, 13, 17, 18, 32, 4, 19, 6, 3, 37, 1, 12, 29, 18, 37, 13, 7, 13, 7, 22, 39, 31, 37, 10, 24, 39, 19, 3]
private theorem shift15 : steps timesX 41 col14 = col15 := by decide
private def col16 : List Nat := [12, 21, 37, 18, 9, 32, 7, 5, 23, 16, 1, 36, 23, 31, 3, 14, 1, 33, 18, 22, 36, 7, 2, 19, 3, 27, 4, 40, 25, 40, 30, 12, 1, 9, 31, 28, 18, 36, 26, 5, 36, 39, 22, 15, 3, 21, 40, 1]
private theorem shift16 : steps timesX 41 col15 = col16 := by decide
private def col17 : List Nat := [17, 28, 0, 2, 26, 14, 35, 7, 5, 23, 20, 13, 21, 38, 35, 10, 6, 6, 31, 0, 25, 40, 4, 6, 28, 18, 27, 6, 36, 26, 38, 21, 28, 32, 38, 13, 10, 27, 9, 0, 17, 40, 28, 14, 32, 0, 12, 21]
private theorem shift17 : steps timesX 41 col16 = col17 := by decide
private def col18 : List Nat := [10, 30, 39, 7, 40, 38, 3, 33, 27, 33, 19, 5, 11, 34, 35, 28, 35, 18, 8, 12, 11, 29, 6, 5, 20, 24, 31, 19, 6, 1, 20, 19, 18, 14, 12, 19, 18, 37, 11, 32, 3, 4, 6, 22, 32, 25, 19, 28]
private theorem shift18 : steps timesX 41 col17 = col18 := by decide
private def col19 : List Nat := [29, 15, 8, 23, 19, 39, 18, 4, 39, 6, 3, 36, 11, 14, 13, 8, 2, 23, 18, 0, 0, 20, 5, 11, 24, 26, 36, 1, 19, 21, 33, 7, 38, 30, 40, 17, 9, 2, 19, 18, 29, 40, 39, 8, 31, 35, 24, 10]
private theorem shift19 : steps timesX 41 col18 = col19 := by decide
private def col20 : List Nat := [19, 9, 19, 1, 22, 27, 20, 3, 7, 39, 1, 34, 2, 4, 13, 5, 8, 16, 27, 40, 12, 31, 37, 14, 2, 29, 22, 2, 8, 40, 0, 33, 32, 18, 0, 0, 6, 13, 5, 30, 20, 6, 18, 4, 16, 21, 14, 19]
private theorem shift20 : steps timesX 41 col19 = col20 := by decide
private def col21 : List Nat := [31, 11, 36, 16, 30, 16, 30, 35, 22, 27, 8, 35, 2, 7, 27, 28, 9, 5, 4, 38, 2, 6, 21, 14, 8, 1, 8, 29, 27, 4, 30, 2, 13, 10, 36, 38, 8, 35, 13, 16, 28, 9, 21, 20, 22, 17, 16, 39]
private theorem shift21 : steps timesX 41 col20 = col21 := by decide
private def col22 : List Nat := [24, 10, 36, 38, 17, 23, 32, 14, 24, 4, 35, 26, 15, 9, 5, 1, 31, 11, 3, 18, 11, 5, 33, 11, 32, 20, 38, 10, 38, 37, 31, 15, 1, 2, 19, 12, 37, 22, 3, 4, 2, 4, 14, 16, 13, 22, 17, 28]
private theorem shift22 : steps timesX 41 col21 = col22 := by decide
private def col23 : List Nat := [18, 25, 7, 10, 29, 8, 39, 15, 28, 10, 36, 21, 21, 32, 35, 24, 34, 25, 31, 11, 25, 38, 31, 35, 23, 6, 5, 18, 13, 26, 35, 14, 33, 20, 25, 33, 19, 40, 33, 13, 33, 37, 30, 33, 34, 11, 17, 40]
private theorem shift23 : steps timesX 41 col22 = col23 := by decide
private def col24 : List Nat := [12, 7, 5, 3, 15, 32, 19, 8, 31, 25, 22, 10, 25, 9, 18, 38, 33, 34, 14, 15, 17, 14, 1, 5, 11, 19, 36, 38, 2, 14, 36, 29, 27, 25, 31, 15, 25, 30, 17, 38, 31, 27, 24, 25, 13, 16, 22, 5]
private theorem shift24 : steps timesX 41 col23 = col24 := by decide
private def col25 : List Nat := [28, 21, 37, 38, 4, 1, 32, 26, 30, 6, 4, 15, 6, 8, 22, 37, 0, 1, 40, 31, 29, 26, 25, 31, 3, 40, 38, 24, 24, 32, 20, 0, 29, 6, 19, 29, 25, 19, 5, 7, 12, 3, 12, 6, 29, 31, 18, 15]
private theorem shift25 : steps timesX 41 col24 = col25 := by decide
private def col26 : List Nat := [27, 6, 12, 17, 31, 33, 22, 32, 40, 9, 14, 35, 2, 23, 23, 33, 21, 17, 5, 3, 11, 23, 21, 4, 29, 33, 11, 4, 24, 18, 24, 13, 24, 16, 19, 40, 0, 8, 3, 10, 15, 35, 19, 13, 30, 10, 36, 14]
private theorem shift26 : steps timesX 41 col25 = col26 := by decide
private def col27 : List Nat := [6, 12, 18, 7, 0, 32, 28, 19, 14, 19, 19, 2, 24, 8, 1, 6, 32, 8, 7, 5, 2, 18, 17, 34, 31, 1, 37, 17, 15, 22, 8, 1, 13, 19, 19, 5, 3, 13, 10, 35, 19, 22, 33, 34, 22, 0, 4, 5]
private theorem shift27 : steps timesX 41 col26 = col27 := by decide
private def col28 : List Nat := [28, 2, 26, 26, 8, 32, 25, 3, 34, 38, 2, 35, 34, 7, 37, 23, 31, 17, 20, 21, 9, 22, 39, 27, 38, 27, 6, 26, 10, 1, 23, 4, 18, 17, 35, 32, 19, 19, 5, 16, 22, 0, 8, 4, 20, 1, 35, 31]
private theorem shift28 : steps timesX 41 col27 = col28 := by decide
private def col29 : List Nat := [27, 20, 36, 35, 7, 25, 1, 9, 24, 9, 14, 18, 9, 4, 1, 7, 40, 37, 4, 8, 16, 36, 19, 38, 12, 35, 14, 23, 31, 22, 17, 22, 2, 12, 38, 14, 39, 5, 6, 34, 25, 7, 5, 3, 33, 29, 25, 35]
private theorem shift29 : steps timesX 41 col28 = col29 := by decide
private def col30 : List Nat := [28, 5, 25, 33, 25, 18, 4, 34, 25, 21, 26, 22, 33, 36, 13, 15, 28, 34, 15, 13, 16, 40, 21, 10, 36, 26, 35, 33, 21, 14, 18, 33, 26, 30, 11, 32, 7, 21, 21, 27, 25, 16, 7, 8, 26, 13, 40, 15]
private theorem shift30 : steps timesX 41 col29 = col30 := by decide
private def col31 : List Nat := [1, 36, 35, 27, 30, 12, 0, 38, 9, 38, 34, 29, 12, 29, 17, 27, 40, 6, 6, 18, 25, 39, 10, 20, 4, 25, 31, 10, 20, 5, 35, 16, 16, 1, 7, 7, 19, 26, 0, 0, 20, 19, 32, 7, 14, 36, 35, 6]
private theorem shift31 : steps timesX 41 col30 = col31 := by decide
private def col32 : List Nat := [7, 6, 7, 34, 25, 5, 6, 7, 15, 33, 3, 26, 24, 10, 21, 38, 4, 32, 10, 18, 18, 7, 30, 39, 40, 1, 20, 4, 19, 21, 10, 14, 13, 11, 24, 31, 0, 22, 38, 12, 10, 11, 0, 17, 27, 29, 29, 4]
private theorem shift32 : steps timesX 41 col31 = col32 := by decide
private def col33 : List Nat := [33, 27, 35, 28, 24, 39, 35, 0, 7, 21, 38, 7, 10, 16, 23, 34, 27, 37, 8, 34, 33, 28, 12, 18, 29, 4, 37, 34, 7, 1, 14, 20, 4, 31, 27, 7, 29, 12, 3, 25, 1, 11, 12, 15, 34, 24, 25, 35]
private theorem shift33 : steps timesX 41 col32 = col33 := by decide
private def col34 : List Nat := [12, 33, 30, 3, 3, 18, 27, 32, 23, 31, 8, 0, 35, 20, 40, 19, 5, 2, 26, 16, 4, 29, 5, 24, 2, 33, 15, 25, 5, 29, 12, 7, 3, 24, 6, 6, 37, 35, 10, 10, 29, 24, 39, 3, 6, 4, 20, 10]
private theorem shift34 : steps timesX 41 col33 = col34 := by decide
private def col35 : List Nat := [37, 15, 15, 19, 39, 8, 37, 14, 16, 40, 21, 8, 6, 32, 7, 14, 3, 21, 0, 14, 7, 5, 4, 35, 1, 18, 14, 16, 21, 18, 5, 29, 34, 8, 21, 39, 6, 7, 7, 4, 30, 39, 5, 5, 38, 16, 6, 20]
private theorem shift35 : steps timesX 41 col34 = col35 := by decide
private def col36 : List Nat := [13, 32, 2, 2, 3, 25, 0, 22, 0, 3, 20, 40, 22, 16, 28, 29, 27, 12, 17, 33, 0, 4, 7, 18, 1, 12, 3, 22, 21, 28, 13, 14, 29, 7, 27, 31, 31, 36, 27, 15, 23, 14, 20, 40, 4, 26, 9, 1]
private theorem shift36 : steps timesX 41 col35 = col36 := by decide
private def col37 : List Nat := [39, 5, 20, 40, 6, 34, 8, 8, 32, 13, 29, 32, 20, 23, 9, 16, 35, 33, 32, 25, 29, 24, 23, 33, 33, 16, 25, 12, 23, 25, 40, 34, 17, 7, 7, 31, 29, 33, 22, 37, 39, 36, 27, 15, 4, 38, 34, 20]
private theorem shift37 : steps timesX 41 col36 = col37 := by decide
private def col38 : List Nat := [1, 32, 14, 15, 35, 29, 26, 6, 4, 2, 23, 4, 8, 25, 9, 26, 32, 5, 0, 26, 18, 36, 40, 21, 12, 31, 28, 12, 27, 32, 7, 23, 27, 9, 1, 23, 25, 18, 29, 29, 9, 1, 7, 26, 36, 36, 4, 9]
private theorem shift38 : steps timesX 41 col37 = col38 := by decide
private def col39 : List Nat := [3, 11, 23, 32, 33, 33, 2, 15, 34, 17, 22, 33, 11, 5, 25, 35, 34, 28, 27, 1, 4, 14, 32, 18, 12, 39, 19, 32, 9, 34, 23, 18, 1, 6, 11, 34, 2, 29, 38, 22, 36, 10, 14, 22, 30, 3, 7, 34]
private theorem shift39 : steps timesX 41 col38 = col39 := by decide
private def col40 : List Nat := [34, 26, 6, 2, 37, 21, 15, 16, 38, 15, 27, 15, 5, 15, 21, 14, 3, 0, 9, 40, 28, 39, 14, 16, 14, 21, 2, 27, 5, 13, 16, 30, 14, 40, 20, 15, 8, 11, 35, 3, 24, 20, 26, 37, 19, 11, 4, 16]
private theorem shift40 : steps timesX 41 col39 = col40 := by decide
private def col41 : List Nat := [2, 20, 17, 33, 32, 15, 32, 33, 34, 23, 13, 22, 34, 25, 4, 38, 9, 23, 22, 17, 34, 34, 40, 34, 30, 22, 3, 9, 22, 8, 11, 8, 2, 28, 20, 18, 40, 33, 12, 12, 31, 39, 20, 16, 12, 0, 21, 30]
private theorem shift41 : steps timesX 41 col40 = col41 := by decide
private def col42 : List Nat := [11, 18, 0, 3, 8, 32, 8, 26, 38, 5, 34, 33, 1, 16, 30, 8, 13, 14, 7, 31, 21, 13, 32, 10, 5, 30, 10, 25, 25, 4, 38, 2, 26, 33, 24, 15, 21, 4, 3, 15, 27, 38, 40, 33, 34, 38, 14, 11]
private theorem shift42 : steps timesX 41 col41 = col42 := by decide
private def col43 : List Nat := [2, 32, 4, 5, 29, 0, 21, 19, 5, 8, 20, 13, 14, 6, 38, 35, 5, 8, 32, 8, 20, 21, 39, 13, 7, 36, 20, 4, 11, 24, 20, 29, 0, 25, 32, 30, 11, 15, 6, 39, 2, 36, 40, 37, 8, 31, 13, 36]
private theorem shift43 : steps timesX 41 col42 = col43 := by decide
private def col44 : List Nat := [14, 37, 10, 14, 18, 9, 7, 29, 27, 36, 30, 21, 23, 9, 0, 7, 20, 10, 26, 22, 3, 13, 35, 15, 38, 38, 28, 34, 37, 14, 21, 0, 20, 36, 39, 18, 18, 9, 0, 9, 4, 12, 2, 39, 1, 5, 20, 39]
private theorem shift44 : steps timesX 41 col43 = col44 := by decide
private def col45 : List Nat := [26, 40, 38, 25, 21, 0, 9, 13, 10, 40, 12, 30, 4, 26, 11, 13, 39, 11, 21, 39, 15, 34, 4, 10, 13, 26, 20, 8, 5, 31, 31, 39, 25, 16, 38, 7, 34, 18, 37, 35, 28, 35, 33, 14, 14, 30, 21, 27]
private theorem shift45 : steps timesX 41 col44 = col45 := by decide
private def col46 : List Nat := [35, 8, 27, 27, 32, 33, 14, 19, 38, 34, 26, 20, 36, 16, 26, 33, 12, 34, 5, 18, 10, 8, 10, 17, 16, 10, 37, 1, 14, 38, 38, 14, 31, 12, 11, 29, 23, 29, 29, 20, 31, 10, 32, 7, 34, 16, 4, 1]
private theorem shift46 : steps timesX 41 col45 = col46 := by decide
private def col47 : List Nat := [17, 26, 35, 15, 9, 9, 12, 17, 39, 39, 25, 21, 0, 3, 40, 0, 11, 40, 14, 10, 18, 28, 10, 5, 31, 33, 25, 20, 15, 37, 17, 23, 20, 20, 39, 32, 16, 10, 31, 39, 36, 17, 31, 19, 13, 16, 31, 37]
private theorem shift47 : steps timesX 41 col46 = col47 := by decide
private theorem first_column : col0 = oneP := by decide
def columns := [col0, col1, col2, col3, col4, col5, col6, col7, col8, col9, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39, col40, col41, col42, col43, col44, col45, col46, col47]
theorem frobenius_columns : columns.head? = some oneP ∧ columns.drop 1 = (columns.take 47).map (steps timesX 41) := by
  constructor
  · rfl
  · simp only [columns, List.take, List.map, List.drop, shift1, shift2, shift3, shift4, shift5, shift6, shift7, shift8, shift9, shift10, shift11, shift12, shift13, shift14, shift15, shift16, shift17, shift18, shift19, shift20, shift21, shift22, shift23, shift24, shift25, shift26, shift27, shift28, shift29, shift30, shift31, shift32, shift33, shift34, shift35, shift36, shift37, shift38, shift39, shift40, shift41, shift42, shift43, shift44, shift45, shift46, shift47]
def combine (cols : List (List Nat)) (v : List Nat) :=
  (cols.zip v).foldl (fun acc p => addScaled acc p.1 p.2) zeroP
def frob (v : List Nat) := combine columns v
def mulP (u v : List Nat) :=
  combine ((List.range 48).map (fun i => steps timesX i u)) v
def h8 : List Nat := [19, 28, 7, 5, 3, 24, 3, 40, 7, 6, 9, 20, 14, 26, 38, 3, 17, 7, 35, 11, 30, 2, 8, 25, 28, 30, 32, 38, 9, 12, 13, 40, 33, 34, 5, 26, 15, 34, 39, 10, 37, 24, 39, 24, 15, 31, 3, 36]
theorem step8 : steps frob 8 xP = h8 := by decide
def h16 : List Nat := [29, 1, 24, 32, 15, 9, 38, 10, 36, 25, 31, 38, 19, 39, 29, 3, 30, 33, 8, 4, 13, 26, 12, 34, 4, 21, 39, 22, 26, 16, 15, 39, 6, 12, 10, 39, 22, 27, 32, 2, 34, 12, 27, 32, 16, 35, 18, 36]
theorem step16 : steps frob 8 h8 = h16 := by decide
def inv16 : List Nat := [18, 2, 27, 33, 20, 39, 16, 15, 31, 4, 19, 24, 40, 19, 9, 4, 13, 7, 27, 1, 34, 37, 6, 9, 40, 17, 36, 10, 9, 33, 8, 18, 26, 1, 9, 15, 8, 39, 16, 7, 30, 12, 32, 8, 36, 8, 16, 29]
theorem unit16 : mulP (addScaled h16 xP 40) inv16 = oneP := by decide
def h24 : List Nat := [33, 19, 30, 11, 7, 34, 30, 36, 23, 31, 11, 31, 13, 32, 7, 8, 33, 20, 32, 24, 27, 36, 19, 14, 38, 30, 17, 13, 7, 17, 23, 40, 37, 5, 29, 18, 34, 16, 35, 20, 5, 20, 7, 28, 22, 0, 31, 35]
theorem step24 : steps frob 8 h16 = h24 := by decide
def inv24 : List Nat := [32, 11, 36, 19, 26, 9, 34, 12, 1, 27, 3, 29, 35, 36, 10, 17, 25, 8, 23, 32, 38, 34, 38, 28, 37, 32, 0, 36, 9, 21, 1, 21, 15, 18, 27, 6, 15, 35, 39, 14, 3, 16, 37, 17, 1, 6, 11, 15]
theorem unit24 : mulP (addScaled h24 xP 40) inv24 = oneP := by decide
def h32 : List Nat := [29, 19, 21, 30, 25, 38, 20, 6, 2, 28, 3, 3, 5, 37, 5, 0, 27, 40, 18, 9, 32, 32, 7, 11, 37, 0, 3, 26, 38, 35, 37, 14, 11, 39, 28, 5, 26, 32, 31, 25, 5, 26, 32, 39, 35, 20, 10, 17]
theorem step32 : steps frob 8 h24 = h32 := by decide
def h40 : List Nat := [31, 0, 39, 23, 25, 0, 40, 26, 32, 32, 8, 28, 13, 34, 29, 37, 3, 35, 5, 25, 33, 16, 7, 9, 14, 20, 38, 23, 30, 34, 21, 40, 5, 31, 40, 24, 13, 34, 12, 6, 29, 8, 14, 5, 37, 40, 16, 15]
theorem step40 : steps frob 8 h32 = h40 := by decide
theorem step48 : steps frob 8 h40 = xP := by decide

theorem frobenius48 : steps frob 48 xP = xP := by
  have cat (n m : Nat) (v : List Nat) :
      steps frob (n+m) v = steps frob m (steps frob n v) := by
    induction n generalizing v with
    | zero => simp [steps]
    | succ n ih =>
      rw [Nat.succ_add]
      exact ih (frob v)
  change steps frob (40+8) xP = xP
  rw [cat 40 8, cat 32 8, cat 24 8, cat 16 8, cat 8 8, step8, step16, step24, step32, step40, step48]

#print axioms frobenius_columns
#print axioms frobenius48
#print axioms unit16
#print axioms unit24
end Degree48

