import Pool
import Szekeres

/-! Integer certificates. Each ceiling and cap is checked by the kernel.
The method follows Mukunda and Patel. See Rounded.md for provenance. -/
namespace Erdos902
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : Digraph V}

private theorem seed {n : ℕ} (ht : G.IsTournament) (hn : n+1 ≤ Fintype.card V)
    (hs : HasPropertyS G (n+1)) : Level G n (n+2) := by
  have one (F : Finset V) (hF : F.card = n+1) : 1 ≤ (witnesses G F).card := by
    obtain ⟨x,_,hx⟩ := hs F hF
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  intro A ha
  exact fresh_witnesses ht hn (by decide : 0 < 1) one A (by omega)

private theorem on_f {n B : ℕ}
    (bound : ∀ {V : Type} [Fintype V] {G : Digraph V}, G.IsTournament →
      n ≤ Fintype.card V → HasPropertyS G n → B ≤ Fintype.card V) : B ≤ f n := by
  obtain ⟨m,hm,hG⟩ := tournament_exists n
  refine le_csInf ⟨m,hm,hG⟩ ?_
  rintro k ⟨hk,G,ht,hs⟩
  simpa using bound ht (by simpa using hk : n ≤ Fintype.card (Fin k)) hs

set_option maxHeartbeats 2000000 in
theorem lower_5 : 122 ≤ f 5 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l4 : Level G 4 6 := seed (n := 4) ht hn hs
  have a3_4 : Round G 3 13 4 6 := start ht l4 (by decide)
  have a3_3 : Round G 3 13 3 15 := descend ht l4 (by omega) a3_4 (by decide)
  have a3_2 : Round G 3 13 2 33 := descend ht l4 (by omega) a3_3 (by decide)
  have a3_1 : Round G 3 13 1 67 := descend ht l4 (by omega) a3_2 (by decide)
  have a3_0 : Round G 3 13 0 127 := descend ht l4 (by omega) a3_1 (by decide)
  have l3 : Level G 3 14 := exclude a3_0 (by omega)

  have a2_3 : Round G 2 29 3 14 := start ht l3 (by decide)
  have a2_2 : Round G 2 29 2 30 := descend ht l3 (by omega) a2_3 (by decide)
  have a2_1 : Round G 2 29 1 61 := descend ht l3 (by omega) a2_2 (by decide)
  have a2_0 : Round G 2 29 0 120 := descend ht l3 (by omega) a2_1 (by decide)
  have l2 : Level G 2 30 := exclude a2_0 (by omega)
  have b := witness_amplification ht (by omega : 2 ≤ Fintype.card V)
    (by decide : 0 < 30) l2 2 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_5

set_option maxHeartbeats 2000000 in
theorem lower_6 : 282 ≤ f 6 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l5 : Level G 5 7 := seed (n := 5) ht hn hs
  have a4_5 : Round G 4 15 5 7 := start ht l5 (by decide)
  have a4_4 : Round G 4 15 4 20 := descend ht l5 (by omega) a4_5 (by decide)
  have a4_3 : Round G 4 15 3 48 := descend ht l5 (by omega) a4_4 (by decide)
  have a4_2 : Round G 4 15 2 104 := descend ht l5 (by omega) a4_3 (by decide)
  have a4_1 : Round G 4 15 1 209 := descend ht l5 (by omega) a4_2 (by decide)
  have a4_0 : Round G 4 15 0 394 := descend ht l5 (by omega) a4_1 (by decide)
  have l4 : Level G 4 16 := exclude a4_0 (by omega)
  have a3_5 : Round G 3 33 5 7 := start ht l5 (by decide)
  have a3_4 : Round G 3 33 4 16 := descend ht l4 (by omega) a3_5 (by decide)
  have a3_3 : Round G 3 33 3 35 := descend ht l4 (by omega) a3_4 (by decide)
  have a3_2 : Round G 3 33 2 73 := descend ht l4 (by omega) a3_3 (by decide)
  have a3_1 : Round G 3 33 1 147 := descend ht l4 (by omega) a3_2 (by decide)
  have a3_0 : Round G 3 33 0 288 := descend ht l4 (by omega) a3_1 (by decide)
  have l3 : Level G 3 34 := exclude a3_0 (by omega)

  have a2_3 : Round G 2 69 3 34 := start ht l3 (by decide)
  have a2_2 : Round G 2 69 2 70 := descend ht l3 (by omega) a2_3 (by decide)
  have a2_1 : Round G 2 69 1 141 := descend ht l3 (by omega) a2_2 (by decide)
  have a2_0 : Round G 2 69 0 280 := descend ht l3 (by omega) a2_1 (by decide)
  have l2 : Level G 2 70 := exclude a2_0 (by omega)
  have b := witness_amplification ht (by omega : 2 ≤ Fintype.card V)
    (by decide : 0 < 70) l2 2 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_6

set_option maxHeartbeats 2000000 in
theorem lower_7 : 666 ≤ f 7 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l6 : Level G 6 8 := seed (n := 6) ht hn hs
  have a5_6 : Round G 5 18 6 8 := start ht l6 (by decide)
  have a5_5 : Round G 5 18 5 21 := descend ht l6 (by omega) a5_6 (by decide)
  have a5_4 : Round G 5 18 4 49 := descend ht l6 (by omega) a5_5 (by decide)
  have a5_3 : Round G 5 18 3 105 := descend ht l6 (by omega) a5_4 (by decide)
  have a5_2 : Round G 5 18 2 210 := descend ht l6 (by omega) a5_3 (by decide)
  have a5_1 : Round G 5 18 1 398 := descend ht l6 (by omega) a5_2 (by decide)
  have a5_0 : Round G 5 18 0 719 := descend ht l6 (by omega) a5_1 (by decide)
  have l5 : Level G 5 19 := exclude a5_0 (by omega)
  have a4_6 : Round G 4 39 6 8 := start ht l6 (by decide)
  have a4_5 : Round G 4 39 5 19 := descend ht l5 (by omega) a4_6 (by decide)
  have a4_4 : Round G 4 39 4 42 := descend ht l5 (by omega) a4_5 (by decide)
  have a4_3 : Round G 4 39 3 89 := descend ht l5 (by omega) a4_4 (by decide)
  have a4_2 : Round G 4 39 2 183 := descend ht l5 (by omega) a4_3 (by decide)
  have a4_1 : Round G 4 39 1 367 := descend ht l5 (by omega) a4_2 (by decide)
  have a4_0 : Round G 4 39 0 718 := descend ht l5 (by omega) a4_1 (by decide)
  have l4 : Level G 4 40 := exclude a4_0 (by omega)
  have a3_5 : Round G 3 81 5 19 := start ht l5 (by decide)
  have a3_4 : Round G 3 81 4 40 := descend ht l4 (by omega) a3_5 (by decide)
  have a3_3 : Round G 3 81 3 83 := descend ht l4 (by omega) a3_4 (by decide)
  have a3_2 : Round G 3 81 2 169 := descend ht l4 (by omega) a3_3 (by decide)
  have a3_1 : Round G 3 81 1 339 := descend ht l4 (by omega) a3_2 (by decide)
  have a3_0 : Round G 3 81 0 672 := descend ht l4 (by omega) a3_1 (by decide)
  have l3 : Level G 3 82 := exclude a3_0 (by omega)

  have a2_3 : Round G 2 165 3 82 := start ht l3 (by decide)
  have a2_2 : Round G 2 165 2 166 := descend ht l3 (by omega) a2_3 (by decide)
  have a2_1 : Round G 2 165 1 333 := descend ht l3 (by omega) a2_2 (by decide)
  have a2_0 : Round G 2 165 0 664 := descend ht l3 (by omega) a2_1 (by decide)
  have l2 : Level G 2 166 := exclude a2_0 (by omega)
  have b := witness_amplification ht (by omega : 2 ≤ Fintype.card V)
    (by decide : 0 < 166) l2 2 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_7

set_option maxHeartbeats 2000000 in
theorem lower_8 : 1498 ≤ f 8 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l7 : Level G 7 9 := seed (n := 7) ht hn hs
  have a6_7 : Round G 6 20 7 9 := start ht l7 (by decide)
  have a6_6 : Round G 6 20 6 26 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 20 5 65 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 20 4 149 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 20 3 317 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 20 2 634 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 20 1 1206 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 20 0 2195 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 21 := exclude a6_0 (by omega)
  have a5_7 : Round G 5 44 7 9 := start ht l7 (by decide)
  have a5_6 : Round G 5 44 6 21 := descend ht l6 (by omega) a5_7 (by decide)
  have a5_5 : Round G 5 44 5 46 := descend ht l6 (by omega) a5_6 (by decide)
  have a5_4 : Round G 5 44 4 97 := descend ht l6 (by omega) a5_5 (by decide)
  have a5_3 : Round G 5 44 3 199 := descend ht l6 (by omega) a5_4 (by decide)
  have a5_2 : Round G 5 44 2 398 := descend ht l6 (by omega) a5_3 (by decide)
  have a5_1 : Round G 5 44 1 779 := descend ht l6 (by omega) a5_2 (by decide)
  have a5_0 : Round G 5 44 0 1493 := descend ht l6 (by omega) a5_1 (by decide)
  have l5 : Level G 5 45 := exclude a5_0 (by omega)
  have a4_6 : Round G 4 91 6 21 := start ht l6 (by decide)
  have a4_5 : Round G 4 91 5 45 := descend ht l5 (by omega) a4_6 (by decide)
  have a4_4 : Round G 4 91 4 94 := descend ht l5 (by omega) a4_5 (by decide)
  have a4_3 : Round G 4 91 3 193 := descend ht l5 (by omega) a4_4 (by decide)
  have a4_2 : Round G 4 91 2 391 := descend ht l5 (by omega) a4_3 (by decide)
  have a4_1 : Round G 4 91 1 783 := descend ht l5 (by omega) a4_2 (by decide)
  have a4_0 : Round G 4 91 0 1551 := descend ht l5 (by omega) a4_1 (by decide)
  have l4 : Level G 4 92 := exclude a4_0 (by omega)
  have a3_5 : Round G 3 185 5 45 := start ht l5 (by decide)
  have a3_4 : Round G 3 185 4 92 := descend ht l4 (by omega) a3_5 (by decide)
  have a3_3 : Round G 3 185 3 187 := descend ht l4 (by omega) a3_4 (by decide)
  have a3_2 : Round G 3 185 2 377 := descend ht l4 (by omega) a3_3 (by decide)
  have a3_1 : Round G 3 185 1 755 := descend ht l4 (by omega) a3_2 (by decide)
  have a3_0 : Round G 3 185 0 1504 := descend ht l4 (by omega) a3_1 (by decide)
  have l3 : Level G 3 186 := exclude a3_0 (by omega)

  have a2_3 : Round G 2 373 3 186 := start ht l3 (by decide)
  have a2_2 : Round G 2 373 2 374 := descend ht l3 (by omega) a2_3 (by decide)
  have a2_1 : Round G 2 373 1 749 := descend ht l3 (by omega) a2_2 (by decide)
  have a2_0 : Round G 2 373 0 1496 := descend ht l3 (by omega) a2_1 (by decide)
  have l2 : Level G 2 374 := exclude a2_0 (by omega)
  have b := witness_amplification ht (by omega : 2 ≤ Fintype.card V)
    (by decide : 0 < 374) l2 2 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_8

set_option maxHeartbeats 2000000 in
theorem lower_9 : 3418 ≤ f 9 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l8 : Level G 8 10 := seed (n := 8) ht hn hs
  have a7_8 : Round G 7 23 8 10 := start ht l8 (by decide)
  have a7_7 : Round G 7 23 7 27 := descend ht l8 (by omega) a7_8 (by decide)
  have a7_6 : Round G 7 23 6 66 := descend ht l8 (by omega) a7_7 (by decide)
  have a7_5 : Round G 7 23 5 149 := descend ht l8 (by omega) a7_6 (by decide)
  have a7_4 : Round G 7 23 4 315 := descend ht l8 (by omega) a7_5 (by decide)
  have a7_3 : Round G 7 23 3 630 := descend ht l8 (by omega) a7_4 (by decide)
  have a7_2 : Round G 7 23 2 1203 := descend ht l8 (by omega) a7_3 (by decide)
  have a7_1 : Round G 7 23 1 2207 := descend ht l8 (by omega) a7_2 (by decide)
  have a7_0 : Round G 7 23 0 3907 := descend ht l8 (by omega) a7_1 (by decide)
  have l7 : Level G 7 24 := exclude a7_0 (by omega)

  have a6_7 : Round G 6 50 7 24 := start ht l7 (by decide)
  have a6_6 : Round G 6 50 6 53 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 50 5 114 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 50 4 239 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 50 3 489 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 50 2 978 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 50 1 1918 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 50 0 3691 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 51 := exclude a6_0 (by omega)
  have a5_7 : Round G 5 104 7 24 := start ht l7 (by decide)
  have a5_6 : Round G 5 104 6 51 := descend ht l6 (by omega) a5_7 (by decide)
  have a5_5 : Round G 5 104 5 106 := descend ht l6 (by omega) a5_6 (by decide)
  have a5_4 : Round G 5 104 4 217 := descend ht l6 (by omega) a5_5 (by decide)
  have a5_3 : Round G 5 104 3 439 := descend ht l6 (by omega) a5_4 (by decide)
  have a5_2 : Round G 5 104 2 878 := descend ht l6 (by omega) a5_3 (by decide)
  have a5_1 : Round G 5 104 1 1741 := descend ht l6 (by omega) a5_2 (by decide)
  have a5_0 : Round G 5 104 0 3419 := descend ht l6 (by omega) a5_1 (by decide)
  have l5 : Level G 5 105 := exclude a5_0 (by omega)
  have a4_6 : Round G 4 211 6 51 := start ht l6 (by decide)
  have a4_5 : Round G 4 211 5 105 := descend ht l5 (by omega) a4_6 (by decide)
  have a4_4 : Round G 4 211 4 214 := descend ht l5 (by omega) a4_5 (by decide)
  have a4_3 : Round G 4 211 3 433 := descend ht l5 (by omega) a4_4 (by decide)
  have a4_2 : Round G 4 211 2 871 := descend ht l5 (by omega) a4_3 (by decide)
  have a4_1 : Round G 4 211 1 1743 := descend ht l5 (by omega) a4_2 (by decide)
  have a4_0 : Round G 4 211 0 3472 := descend ht l5 (by omega) a4_1 (by decide)
  have l4 : Level G 4 212 := exclude a4_0 (by omega)
  have a3_5 : Round G 3 425 5 105 := start ht l5 (by decide)
  have a3_4 : Round G 3 425 4 212 := descend ht l4 (by omega) a3_5 (by decide)
  have a3_3 : Round G 3 425 3 427 := descend ht l4 (by omega) a3_4 (by decide)
  have a3_2 : Round G 3 425 2 857 := descend ht l4 (by omega) a3_3 (by decide)
  have a3_1 : Round G 3 425 1 1715 := descend ht l4 (by omega) a3_2 (by decide)
  have a3_0 : Round G 3 425 0 3424 := descend ht l4 (by omega) a3_1 (by decide)
  have l3 : Level G 3 426 := exclude a3_0 (by omega)

  have a2_3 : Round G 2 853 3 426 := start ht l3 (by decide)
  have a2_2 : Round G 2 853 2 854 := descend ht l3 (by omega) a2_3 (by decide)
  have a2_1 : Round G 2 853 1 1709 := descend ht l3 (by omega) a2_2 (by decide)
  have a2_0 : Round G 2 853 0 3416 := descend ht l3 (by omega) a2_1 (by decide)
  have l2 : Level G 2 854 := exclude a2_0 (by omega)
  have b := witness_amplification ht (by omega : 2 ≤ Fintype.card V)
    (by decide : 0 < 854) l2 2 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_9

set_option maxHeartbeats 2000000 in
theorem lower_10 : 7495 ≤ f 10 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l9 : Level G 9 11 := seed (n := 9) ht hn hs
  have a8_9 : Round G 8 25 9 11 := start ht l9 (by decide)
  have a8_8 : Round G 8 25 8 32 := descend ht l9 (by omega) a8_9 (by decide)
  have a8_7 : Round G 8 25 7 83 := descend ht l9 (by omega) a8_8 (by decide)
  have a8_6 : Round G 8 25 6 198 := descend ht l9 (by omega) a8_7 (by decide)
  have a8_5 : Round G 8 25 5 440 := descend ht l9 (by omega) a8_6 (by decide)
  have a8_4 : Round G 8 25 4 924 := descend ht l9 (by omega) a8_5 (by decide)
  have a8_3 : Round G 8 25 3 1848 := descend ht l9 (by omega) a8_4 (by decide)
  have a8_2 : Round G 8 25 2 3542 := descend ht l9 (by omega) a8_3 (by decide)
  have a8_1 : Round G 8 25 1 6540 := descend ht l9 (by omega) a8_2 (by decide)
  have a8_0 : Round G 8 25 0 11681 := descend ht l9 (by omega) a8_1 (by decide)
  have l8 : Level G 8 26 := exclude a8_0 (by omega)

  have a7_8 : Round G 7 55 8 26 := start ht l8 (by decide)
  have a7_7 : Round G 7 55 7 57 := descend ht l8 (by omega) a7_8 (by decide)
  have a7_6 : Round G 7 55 6 122 := descend ht l8 (by omega) a7_7 (by decide)
  have a7_5 : Round G 7 55 5 255 := descend ht l8 (by omega) a7_6 (by decide)
  have a7_4 : Round G 7 55 4 521 := descend ht l8 (by omega) a7_5 (by decide)
  have a7_3 : Round G 7 55 3 1042 := descend ht l8 (by omega) a7_4 (by decide)
  have a7_2 : Round G 7 55 2 2046 := descend ht l8 (by omega) a7_3 (by decide)
  have a7_1 : Round G 7 55 1 3947 := descend ht l8 (by omega) a7_2 (by decide)
  have a7_0 : Round G 7 55 0 7488 := descend ht l8 (by omega) a7_1 (by decide)
  have l7 : Level G 7 56 := exclude a7_0 (by omega)

  have a6_7 : Round G 6 114 7 56 := start ht l7 (by decide)
  have a6_6 : Round G 6 114 6 117 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 114 5 241 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 114 4 491 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 114 3 991 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 114 2 1982 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 114 1 3931 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 114 0 7729 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 115 := exclude a6_0 (by omega)
  have a5_7 : Round G 5 232 7 56 := start ht l7 (by decide)
  have a5_6 : Round G 5 232 6 115 := descend ht l6 (by omega) a5_7 (by decide)
  have a5_5 : Round G 5 232 5 234 := descend ht l6 (by omega) a5_6 (by decide)
  have a5_4 : Round G 5 232 4 473 := descend ht l6 (by omega) a5_5 (by decide)
  have a5_3 : Round G 5 232 3 951 := descend ht l6 (by omega) a5_4 (by decide)
  have a5_2 : Round G 5 232 2 1902 := descend ht l6 (by omega) a5_3 (by decide)
  have a5_1 : Round G 5 232 1 3789 := descend ht l6 (by omega) a5_2 (by decide)
  have a5_0 : Round G 5 232 0 7516 := descend ht l6 (by omega) a5_1 (by decide)
  have l5 : Level G 5 233 := exclude a5_0 (by omega)
  have a4_6 : Round G 4 467 6 115 := start ht l6 (by decide)
  have a4_5 : Round G 4 467 5 233 := descend ht l5 (by omega) a4_6 (by decide)
  have a4_4 : Round G 4 467 4 470 := descend ht l5 (by omega) a4_5 (by decide)
  have a4_3 : Round G 4 467 3 945 := descend ht l5 (by omega) a4_4 (by decide)
  have a4_2 : Round G 4 467 2 1895 := descend ht l5 (by omega) a4_3 (by decide)
  have a4_1 : Round G 4 467 1 3791 := descend ht l5 (by omega) a4_2 (by decide)
  have a4_0 : Round G 4 467 0 7568 := descend ht l5 (by omega) a4_1 (by decide)
  have l4 : Level G 4 468 := exclude a4_0 (by omega)
  have b := witness_amplification ht (by omega : 4 ≤ Fintype.card V)
    (by decide : 0 < 468) l4 4 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_10

set_option maxHeartbeats 2000000 in
theorem lower_11 : 16607 ≤ f 11 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l10 : Level G 10 12 := seed (n := 10) ht hn hs
  have a9_10 : Round G 9 28 10 12 := start ht l10 (by decide)
  have a9_9 : Round G 9 28 9 33 := descend ht l10 (by omega) a9_10 (by decide)
  have a9_8 : Round G 9 28 8 83 := descend ht l10 (by omega) a9_9 (by decide)
  have a9_7 : Round G 9 28 7 194 := descend ht l10 (by omega) a9_8 (by decide)
  have a9_6 : Round G 9 28 6 427 := descend ht l10 (by omega) a9_7 (by decide)
  have a9_5 : Round G 9 28 5 893 := descend ht l10 (by omega) a9_6 (by decide)
  have a9_4 : Round G 9 28 4 1786 := descend ht l10 (by omega) a9_5 (by decide)
  have a9_3 : Round G 9 28 3 3435 := descend ht l10 (by omega) a9_4 (by decide)
  have a9_2 : Round G 9 28 2 6380 := descend ht l10 (by omega) a9_3 (by decide)
  have a9_1 : Round G 9 28 1 11485 := descend ht l10 (by omega) a9_2 (by decide)
  have a9_0 : Round G 9 28 0 20101 := descend ht l10 (by omega) a9_1 (by decide)
  have l9 : Level G 9 29 := exclude a9_0 (by omega)

  have a8_9 : Round G 8 61 9 29 := start ht l9 (by decide)
  have a8_8 : Round G 8 61 8 65 := descend ht l9 (by omega) a8_9 (by decide)
  have a8_7 : Round G 8 61 7 141 := descend ht l9 (by omega) a8_8 (by decide)
  have a8_6 : Round G 8 61 6 299 := descend ht l9 (by omega) a8_7 (by decide)
  have a8_5 : Round G 8 61 5 621 := descend ht l9 (by omega) a8_6 (by decide)
  have a8_4 : Round G 8 61 4 1265 := descend ht l9 (by omega) a8_5 (by decide)
  have a8_3 : Round G 8 61 3 2530 := descend ht l9 (by omega) a8_4 (by decide)
  have a8_2 : Round G 8 61 2 4976 := descend ht l9 (by omega) a8_3 (by decide)
  have a8_1 : Round G 8 61 1 9632 := descend ht l9 (by omega) a8_2 (by decide)
  have a8_0 : Round G 8 61 0 18363 := descend ht l9 (by omega) a8_1 (by decide)
  have l8 : Level G 8 62 := exclude a8_0 (by omega)

  have a7_8 : Round G 7 127 8 62 := start ht l8 (by decide)
  have a7_7 : Round G 7 127 7 129 := descend ht l8 (by omega) a7_8 (by decide)
  have a7_6 : Round G 7 127 6 265 := descend ht l8 (by omega) a7_7 (by decide)
  have a7_5 : Round G 7 127 5 539 := descend ht l8 (by omega) a7_6 (by decide)
  have a7_4 : Round G 7 127 4 1087 := descend ht l8 (by omega) a7_5 (by decide)
  have a7_3 : Round G 7 127 3 2174 := descend ht l8 (by omega) a7_4 (by decide)
  have a7_2 : Round G 7 127 2 4314 := descend ht l8 (by omega) a7_3 (by decide)
  have a7_1 : Round G 7 127 1 8495 := descend ht l8 (by omega) a7_2 (by decide)
  have a7_0 : Round G 7 127 0 16600 := descend ht l8 (by omega) a7_1 (by decide)
  have l7 : Level G 7 128 := exclude a7_0 (by omega)

  have a6_7 : Round G 6 258 7 128 := start ht l7 (by decide)
  have a6_6 : Round G 6 258 6 261 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 258 5 529 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 258 4 1067 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 258 3 2143 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 258 2 4286 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 258 1 8540 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 258 0 16951 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 259 := exclude a6_0 (by omega)
  have b := witness_amplification ht (by omega : 6 ≤ Fintype.card V)
    (by decide : 0 < 259) l6 6 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_11

set_option maxHeartbeats 2000000 in
theorem lower_12 : 35974 ≤ f 12 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l11 : Level G 11 13 := seed (n := 11) ht hn hs
  have a10_11 : Round G 10 30 11 13 := start ht l11 (by decide)
  have a10_10 : Round G 10 30 10 38 := descend ht l11 (by omega) a10_11 (by decide)
  have a10_9 : Round G 10 30 9 100 := descend ht l11 (by omega) a10_10 (by decide)
  have a10_8 : Round G 10 30 8 245 := descend ht l11 (by omega) a10_9 (by decide)
  have a10_7 : Round G 10 30 7 564 := descend ht l11 (by omega) a10_8 (by decide)
  have a10_6 : Round G 10 30 6 1231 := descend ht l11 (by omega) a10_7 (by decide)
  have a10_5 : Round G 10 30 5 2565 := descend ht l11 (by omega) a10_6 (by decide)
  have a10_4 : Round G 10 30 4 5130 := descend ht l11 (by omega) a10_5 (by decide)
  have a10_3 : Round G 10 30 3 9894 := descend ht l11 (by omega) a10_4 (by decide)
  have a10_2 : Round G 10 30 2 18469 := descend ht l11 (by omega) a10_3 (by decide)
  have a10_1 : Round G 10 30 1 33476 := descend ht l11 (by omega) a10_2 (by decide)
  have a10_0 : Round G 10 30 0 59078 := descend ht l11 (by omega) a10_1 (by decide)
  have l10 : Level G 10 31 := exclude a10_0 (by omega)

  have a9_10 : Round G 9 66 10 31 := start ht l10 (by decide)
  have a9_9 : Round G 9 66 9 68 := descend ht l10 (by omega) a9_10 (by decide)
  have a9_8 : Round G 9 66 8 147 := descend ht l10 (by omega) a9_9 (by decide)
  have a9_7 : Round G 9 66 7 310 := descend ht l10 (by omega) a9_8 (by decide)
  have a9_6 : Round G 9 66 6 642 := descend ht l10 (by omega) a9_7 (by decide)
  have a9_5 : Round G 9 66 5 1306 := descend ht l10 (by omega) a9_6 (by decide)
  have a9_4 : Round G 9 66 4 2612 := descend ht l10 (by omega) a9_5 (by decide)
  have a9_3 : Round G 9 66 3 5143 := descend ht l10 (by omega) a9_4 (by decide)
  have a9_2 : Round G 9 66 2 9975 := descend ht l10 (by omega) a9_3 (by decide)
  have a9_1 : Round G 9 66 1 19071 := descend ht l10 (by omega) a9_2 (by decide)
  have a9_0 : Round G 9 66 0 35965 := descend ht l10 (by omega) a9_1 (by decide)
  have l9 : Level G 9 67 := exclude a9_0 (by omega)

  have a8_9 : Round G 8 137 9 67 := start ht l9 (by decide)
  have a8_8 : Round G 8 137 8 140 := descend ht l9 (by omega) a8_9 (by decide)
  have a8_7 : Round G 8 137 7 289 := descend ht l9 (by omega) a8_8 (by decide)
  have a8_6 : Round G 8 137 6 592 := descend ht l9 (by omega) a8_7 (by decide)
  have a8_5 : Round G 8 137 5 1203 := descend ht l9 (by omega) a8_6 (by decide)
  have a8_4 : Round G 8 137 4 2425 := descend ht l9 (by omega) a8_5 (by decide)
  have a8_3 : Round G 8 137 3 4850 := descend ht l9 (by omega) a8_4 (by decide)
  have a8_2 : Round G 8 137 2 9629 := descend ht l9 (by omega) a8_3 (by decide)
  have a8_1 : Round G 8 137 1 18980 := descend ht l9 (by omega) a8_2 (by decide)
  have a8_0 : Round G 8 137 0 37149 := descend ht l9 (by omega) a8_1 (by decide)
  have l8 : Level G 8 138 := exclude a8_0 (by omega)

  have a7_8 : Round G 7 279 8 138 := start ht l8 (by decide)
  have a7_7 : Round G 7 279 7 281 := descend ht l8 (by omega) a7_8 (by decide)
  have a7_6 : Round G 7 279 6 569 := descend ht l8 (by omega) a7_7 (by decide)
  have a7_5 : Round G 7 279 5 1147 := descend ht l8 (by omega) a7_6 (by decide)
  have a7_4 : Round G 7 279 4 2303 := descend ht l8 (by omega) a7_5 (by decide)
  have a7_3 : Round G 7 279 3 4606 := descend ht l8 (by omega) a7_4 (by decide)
  have a7_2 : Round G 7 279 2 9179 := descend ht l8 (by omega) a7_3 (by decide)
  have a7_1 : Round G 7 279 1 18228 := descend ht l8 (by omega) a7_2 (by decide)
  have a7_0 : Round G 7 279 0 36071 := descend ht l8 (by omega) a7_1 (by decide)
  have l7 : Level G 7 280 := exclude a7_0 (by omega)
  have a6_8 : Round G 6 561 8 138 := start ht l8 (by decide)
  have a6_7 : Round G 6 561 7 280 := descend ht l7 (by omega) a6_8 (by decide)
  have a6_6 : Round G 6 561 6 566 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 561 5 1141 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 561 4 2295 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 561 3 4607 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 561 2 9231 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 561 1 18463 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 561 0 36863 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 562 := exclude a6_0 (by omega)
  have b := witness_amplification ht (by omega : 6 ≤ Fintype.card V)
    (by decide : 0 < 562) l6 6 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_12

set_option maxHeartbeats 2000000 in
theorem lower_13 : 78584 ≤ f 13 := by
  apply on_f
  intro V inst G ht hn hs
  by_contra bad
  have l12 : Level G 12 14 := seed (n := 12) ht hn hs
  have a11_12 : Round G 11 33 12 14 := start ht l12 (by decide)
  have a11_11 : Round G 11 33 11 39 := descend ht l12 (by omega) a11_12 (by decide)
  have a11_10 : Round G 11 33 10 100 := descend ht l12 (by omega) a11_11 (by decide)
  have a11_9 : Round G 11 33 9 240 := descend ht l12 (by omega) a11_10 (by decide)
  have a11_8 : Round G 11 33 8 546 := descend ht l12 (by omega) a11_9 (by decide)
  have a11_7 : Round G 11 33 7 1183 := descend ht l12 (by omega) a11_8 (by decide)
  have a11_6 : Round G 11 33 6 2457 := descend ht l12 (by omega) a11_7 (by decide)
  have a11_5 : Round G 11 33 5 4914 := descend ht l12 (by omega) a11_6 (by decide)
  have a11_4 : Round G 11 33 4 9501 := descend ht l12 (by omega) a11_5 (by decide)
  have a11_3 : Round G 11 33 3 17815 := descend ht l12 (by omega) a11_4 (by decide)
  have a11_2 : Round G 11 33 2 32487 := descend ht l12 (by omega) a11_3 (by decide)
  have a11_1 : Round G 11 33 1 57756 := descend ht l12 (by omega) a11_2 (by decide)
  have a11_0 : Round G 11 33 0 100315 := descend ht l12 (by omega) a11_1 (by decide)
  have l11 : Level G 11 34 := exclude a11_0 (by omega)

  have a10_11 : Round G 10 72 11 34 := start ht l11 (by decide)
  have a10_10 : Round G 10 72 10 76 := descend ht l11 (by omega) a10_11 (by decide)
  have a10_9 : Round G 10 72 9 166 := descend ht l11 (by omega) a10_10 (by decide)
  have a10_8 : Round G 10 72 8 355 := descend ht l11 (by omega) a10_9 (by decide)
  have a10_7 : Round G 10 72 7 745 := descend ht l11 (by omega) a10_8 (by decide)
  have a10_6 : Round G 10 72 6 1537 := descend ht l11 (by omega) a10_7 (by decide)
  have a10_5 : Round G 10 72 5 3121 := descend ht l11 (by omega) a10_6 (by decide)
  have a10_4 : Round G 10 72 4 6242 := descend ht l11 (by omega) a10_5 (by decide)
  have a10_3 : Round G 10 72 3 12306 := descend ht l11 (by omega) a10_4 (by decide)
  have a10_2 : Round G 10 72 2 23929 := descend ht l11 (by omega) a10_3 (by decide)
  have a10_1 : Round G 10 72 1 45919 := descend ht l11 (by omega) a10_2 (by decide)
  have a10_0 : Round G 10 72 0 87007 := descend ht l11 (by omega) a10_1 (by decide)
  have l10 : Level G 10 73 := exclude a10_0 (by omega)

  have a9_10 : Round G 9 149 10 73 := start ht l10 (by decide)
  have a9_9 : Round G 9 149 9 153 := descend ht l10 (by omega) a9_10 (by decide)
  have a9_8 : Round G 9 149 8 318 := descend ht l10 (by omega) a9_9 (by decide)
  have a9_7 : Round G 9 149 7 655 := descend ht l10 (by omega) a9_8 (by decide)
  have a9_6 : Round G 9 149 6 1339 := descend ht l10 (by omega) a9_7 (by decide)
  have a9_5 : Round G 9 149 5 2716 := descend ht l10 (by omega) a9_6 (by decide)
  have a9_4 : Round G 9 149 4 5470 := descend ht l10 (by omega) a9_5 (by decide)
  have a9_3 : Round G 9 149 3 10940 := descend ht l10 (by omega) a9_4 (by decide)
  have a9_2 : Round G 9 149 2 21733 := descend ht l10 (by omega) a9_3 (by decide)
  have a9_1 : Round G 9 149 1 42888 := descend ht l10 (by omega) a9_2 (by decide)
  have a9_0 : Round G 9 149 0 84086 := descend ht l10 (by omega) a9_1 (by decide)
  have l9 : Level G 9 150 := exclude a9_0 (by omega)
  have a8_10 : Round G 8 303 10 73 := start ht l10 (by decide)
  have a8_9 : Round G 8 303 9 150 := descend ht l9 (by omega) a8_10 (by decide)
  have a8_8 : Round G 8 303 8 306 := descend ht l9 (by omega) a8_9 (by decide)
  have a8_7 : Round G 8 303 7 621 := descend ht l9 (by omega) a8_8 (by decide)
  have a8_6 : Round G 8 303 6 1255 := descend ht l9 (by omega) a8_7 (by decide)
  have a8_5 : Round G 8 303 5 2527 := descend ht l9 (by omega) a8_6 (by decide)
  have a8_4 : Round G 8 303 4 5071 := descend ht l9 (by omega) a8_5 (by decide)
  have a8_3 : Round G 8 303 3 10142 := descend ht l9 (by omega) a8_4 (by decide)
  have a8_2 : Round G 8 303 2 20217 := descend ht l9 (by omega) a8_3 (by decide)
  have a8_1 : Round G 8 303 1 40169 := descend ht l9 (by omega) a8_2 (by decide)
  have a8_0 : Round G 8 303 0 79553 := descend ht l9 (by omega) a8_1 (by decide)
  have l8 : Level G 8 304 := exclude a8_0 (by omega)

  have a7_8 : Round G 7 611 8 304 := start ht l8 (by decide)
  have a7_7 : Round G 7 611 7 613 := descend ht l8 (by omega) a7_8 (by decide)
  have a7_6 : Round G 7 611 6 1233 := descend ht l8 (by omega) a7_7 (by decide)
  have a7_5 : Round G 7 611 5 2475 := descend ht l8 (by omega) a7_6 (by decide)
  have a7_4 : Round G 7 611 4 4959 := descend ht l8 (by omega) a7_5 (by decide)
  have a7_3 : Round G 7 611 3 9918 := descend ht l8 (by omega) a7_4 (by decide)
  have a7_2 : Round G 7 611 2 19804 := descend ht l8 (by omega) a7_3 (by decide)
  have a7_1 : Round G 7 611 1 39480 := descend ht l8 (by omega) a7_2 (by decide)
  have a7_0 : Round G 7 611 0 78577 := descend ht l8 (by omega) a7_1 (by decide)
  have l7 : Level G 7 612 := exclude a7_0 (by omega)

  have a6_7 : Round G 6 1226 7 612 := start ht l7 (by decide)
  have a6_6 : Round G 6 1226 6 1229 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 1226 5 2465 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 1226 4 4939 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 1226 3 9887 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 1226 2 19774 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 1226 1 39517 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 1226 0 78908 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 1227 := exclude a6_0 (by omega)
  have b := witness_amplification ht (by omega : 6 ≤ Fintype.card V)
    (by decide : 0 < 1227) l6 6 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.lower_13


/- A finite multiplicity bound without any prescribed neighborhood. -/
set_option maxHeartbeats 2000000 in
theorem multi_7_5 (ht : G.IsTournament) (hn : 7 ≤ Fintype.card V)
    (l7 : Level G 7 5) : 1050 ≤ Fintype.card V := by
  by_contra bad
  have a6_7 : Round G 6 13 7 5 := start ht l7 (by decide)
  have a6_6 : Round G 6 13 6 18 := descend ht l7 (by omega) a6_7 (by decide)
  have a6_5 : Round G 6 13 5 48 := descend ht l7 (by omega) a6_6 (by decide)
  have a6_4 : Round G 6 13 4 108 := descend ht l7 (by omega) a6_5 (by decide)
  have a6_3 : Round G 6 13 3 216 := descend ht l7 (by omega) a6_4 (by decide)
  have a6_2 : Round G 6 13 2 396 := descend ht l7 (by omega) a6_3 (by decide)
  have a6_1 : Round G 6 13 1 680 := descend ht l7 (by omega) a6_2 (by decide)
  have a6_0 : Round G 6 13 0 1107 := descend ht l7 (by omega) a6_1 (by decide)
  have l6 : Level G 6 14 := exclude a6_0 (by omega)
  have a5_6 : Round G 5 30 6 14 := start ht l6 (by decide)
  have a5_5 : Round G 5 30 5 32 := descend ht l6 (by omega) a5_6 (by decide)
  have a5_4 : Round G 5 30 4 70 := descend ht l6 (by omega) a5_5 (by decide)
  have a5_3 : Round G 5 30 3 146 := descend ht l6 (by omega) a5_4 (by decide)
  have a5_2 : Round G 5 30 2 292 := descend ht l6 (by omega) a5_3 (by decide)
  have a5_1 : Round G 5 30 1 566 := descend ht l6 (by omega) a5_2 (by decide)
  have a5_0 : Round G 5 30 0 1064 := descend ht l6 (by omega) a5_1 (by decide)
  have l5 : Level G 5 31 := exclude a5_0 (by omega)
  have a4_5 : Round G 4 63 5 31 := start ht l5 (by decide)
  have a4_4 : Round G 4 63 4 66 := descend ht l5 (by omega) a4_5 (by decide)
  have a4_3 : Round G 4 63 3 137 := descend ht l5 (by omega) a4_4 (by decide)
  have a4_2 : Round G 4 63 2 279 := descend ht l5 (by omega) a4_3 (by decide)
  have a4_1 : Round G 4 63 1 559 := descend ht l5 (by omega) a4_2 (by decide)
  have a4_0 : Round G 4 63 0 1103 := descend ht l5 (by omega) a4_1 (by decide)
  have l4 : Level G 4 64 := exclude a4_0 (by omega)
  have a3_4 : Round G 3 129 4 64 := start ht l4 (by decide)
  have a3_3 : Round G 3 129 3 131 := descend ht l4 (by omega) a3_4 (by decide)
  have a3_2 : Round G 3 129 2 265 := descend ht l4 (by omega) a3_3 (by decide)
  have a3_1 : Round G 3 129 1 531 := descend ht l4 (by omega) a3_2 (by decide)
  have a3_0 : Round G 3 129 0 1056 := descend ht l4 (by omega) a3_1 (by decide)
  have l3 : Level G 3 130 := exclude a3_0 (by omega)
  have a2_3 : Round G 2 261 3 130 := start ht l3 (by decide)
  have a2_2 : Round G 2 261 2 262 := descend ht l3 (by omega) a2_3 (by decide)
  have a2_1 : Round G 2 261 1 525 := descend ht l3 (by omega) a2_2 (by decide)
  have a2_0 : Round G 2 261 0 1048 := descend ht l3 (by omega) a2_1 (by decide)
  have l2 : Level G 2 262 := exclude a2_0 (by omega)
  have b := witness_amplification ht (by omega : 2 ≤ Fintype.card V)
    (by decide : 0 < 262) l2 2 ∅ (by simp)
  simp [witnesses] at b
  omega

#print axioms Erdos902.multi_7_5

end Erdos902
