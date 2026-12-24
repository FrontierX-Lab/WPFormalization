import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedDegrees
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsA
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsB
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsC
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsD
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsE
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsF
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsG
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsH
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRowsI

/-! Back substitution in weight twelve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

open Universal WP.Analysis.DifferentialPolynomials

open WP.External.TopPairing (insertionCoeff)

def Fixed (v : List ℕ → ℝ) : Prop :=
  v [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = 0 ∧
  v [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] = 0 ∧
  v [2, 2, 2, 2, 2, 2, 2, 2, 2, 4] = 0 ∧
  v [2, 2, 2, 2, 2, 2, 2, 2, 3, 3] = 0 ∧
  v [2, 12] = 0 ∧
  v [13] = 0 ∧
  v [3, 11] = 0 ∧
  v [2, 2, 11] = 0

set_option maxHeartbeats 23000000 in
-- Back substitute the independent rows, ending with the two-mark value.
set_option maxRecDepth 32768 in
theorem solve (v : List ℕ → ℝ) (hf : Fixed v)
    (rows : ∀ a b c d x y, evaluate v (Quartic.recK x y) (weight a b c d) = 0)
    : v [4, 4, 4, 4] = 62208 * evaluate v insertionCoeff doubleWeight ∧
      (v [4, 4, 4, 4] = 0 → AtTop v) := by
  obtain ⟨p0, p1, p2, p3, p55, p76, p67, p41⟩ := hf
  obtain ⟨p59, p66, p65, p58, p72, p70, p69, p57, p64, p60, p62, p75, p74⟩ := axis_rows_a v
      rows p76 p67
  obtain ⟨p37, p51, p26, p21, p4, p29, p28, p20, p39, p53, p31⟩ := axis_rows_b v rows p0 p1 p2
      p3 p55 p76 p41 p59 p66 p65 p58 p72 p70 p69 p57 p64 p60 p62 p75 p74
  obtain ⟨p16, p23, p33, p12, p8, p18, p25, p36, p49, p43, p45⟩ := axis_rows_c v rows p0 p1 p3
      p55 p76 p67 p41 p59 p66 p65 p58 p72 p69 p57 p64 p60 p62 p75 p74 p21 p4 p29 p28 p20 p39
      p53 p31
  obtain ⟨p13, p19, p27, p38, p52, p9, p50, p10, p35, p56, p71⟩ := axis_rows_d v rows p0 p2 p55
      p41 p72 p70 p69 p57 p60 p62 p75 p74 p37 p51 p26 p21 p4 p29 p28 p20 p39 p53
  obtain ⟨p6, p34, p11, p22, p47, p24, p46⟩ := axis_rows_e v rows p0 p1 p2 p3 p55 p76 p67 p41
      p59 p66 p65 p58 p72 p69 p57 p64 p60 p62 p75 p74 p37 p51 p26 p21 p4 p29 p28 p20 p39 p53
      p31 p16 p23 p33 p12 p8 p18 p25 p36 p49 p43 p45 p13 p19 p27 p38 p52 p9 p50 p10 p35 p56 p71
  obtain ⟨p5, p17, p42, p32, p44, p48⟩ := axis_rows_f v rows p1 p3 p67 p59 p66 p65 p58 p69 p57
      p64 p60 p62 p75 p74 p31 p16 p23 p33 p12 p8 p18 p25 p36 p49 p43 p45 p10 p35 p56 p71 p6 p34
      p11 p22 p47 p24 p46
  obtain ⟨p14, p63, p61, p40, p15⟩ := axis_rows_g v rows p1 p3 p67 p59 p66 p65 p58 p69 p57 p64
      p60 p62 p75 p74 p31 p16 p23 p33 p12 p8 p18 p25 p36 p49 p43 p45 p10 p35 p56 p71 p6 p34 p11
      p22 p47 p24 p46 p5 p17 p42 p32 p44 p48
  obtain ⟨p30, p54, p7, p73⟩ := axis_rows_h v rows p0 p1 p2 p3 p55 p67 p41 p59 p66 p65 p58 p69
      p57 p64 p60 p62 p75 p74 p37 p51 p26 p21 p4 p29 p20 p39 p53 p31 p16 p23 p33 p12 p8 p18 p25
      p36 p49 p43 p45 p13 p19 p27 p38 p52 p9 p50 p10 p35 p56 p71 p6 p34 p11 p22 p47 p24 p46 p5
      p17 p42 p32 p44 p48 p14 p63 p61 p40 p15
  have p68 := axis_rows_i v _ rfl p0 p1 p2 p3 p55 p76 p67 p41 p59 p66 p65 p58 p72 p70 p69 p57
      p64
      p60 p62 p75 p74 p37 p51 p26 p21 p4 p29 p28 p20 p39 p53 p31 p16 p23 p33 p12 p8 p18 p25 p36
      p49 p43 p45 p13 p19 p27 p38 p52 p9 p50 p10 p35 p56 p71 p6 p34 p11 p22 p47 p24 p46 p5 p17
      p42 p32 p44 p48 p14 p63 p61 p40 p15 p30 p54 p7 p73
  refine ⟨p68, ?_⟩
  intro z68
  have z73 := p73
  have z7 := p7
  have z54 : v [2, 6, 7] = 0 := by
    simpa [z7, z73] using p54
  have z30 : v [2, 2, 3, 3, 3, 3, 3] = 0 := by
    simpa [z7, z54, z73] using p30
  have z15 : v [2, 2, 2, 2, 3, 3, 3, 3] = 0 := by
    simpa [z7, z30, z54, z73] using p15
  have z40 : v [2, 2, 6, 6] = 0 := by
    simpa [z7, z15, z30, z54, z73] using p40
  have z61 : v [3, 3, 5, 5] = 0 := by
    simpa [z7, z15, z30, z40, z54, z68, z73] using p61
  have z63 : v [3, 4, 4, 5] = 0 := by
    simpa [z7, z15, z30, z40, z54, z61, z68, z73] using p63
  have z14 : v [2, 2, 2, 2, 2, 8] = 0 := by
    simpa [z7, z15, z30, z40, z54, z61, z63, z68, z73] using p14
  have z48 : v [2, 3, 5, 6] = 0 := by
    simpa [z7, z14, z15, z30, z40, z54, z61, z63, z68, z73] using p48
  have z44 : v [2, 3, 3, 4, 5] = 0 := by
    simpa [z7, z14, z15, z30, z40, z48, z54, z61, z63, z68, z73] using p44
  have z32 : v [2, 2, 3, 3, 4, 4] = 0 := by
    simpa [z7, z14, z15, z30, z40, z44, z48, z54, z61, z63, z68, z73] using p32
  have z42 : v [2, 3, 3, 3, 3, 4] = 0 := by
    simpa [z7, z14, z15, z30, z32, z40, z44, z48, z54, z61, z63, z68,
      z73] using p42
  have z17 : v [2, 2, 2, 2, 3, 4, 4] = 0 := by
    simpa [z7, z14, z15, z30, z32, z40, z42, z44, z48, z54, z61, z63,
      z68, z73] using p17
  have z5 : v [2, 2, 2, 2, 2, 2, 2, 3, 4] = 0 := by
    simpa [z7, z14, z15, z30, z32, z40, z42, z44, z48, z54, z61, z63,
      z68, z73] using p5
  have z46 : v [2, 3, 4, 4, 4] = 0 := by
    simpa [z5, z7, z14, z15, z30, z32, z40, z42, z44, z48, z54, z61,
      z63, z68, z73] using p46
  have z24 : v [2, 2, 2, 3, 4, 5] = 0 := by
    simpa [z7, z14, z15, z17, z30, z32, z40, z44, z46, z48, z54, z61,
      z63, z68, z73] using p24
  have z47 : v [2, 3, 4, 7] = 0 := by
    simpa [z7, z14, z15, z17, z30, z32, z40, z46, z48, z54, z61, z63,
      z68, z73] using p47
  have z22 : v [2, 2, 2, 3, 3, 3, 4] = 0 := by
    simpa [z5, z7, z14, z15, z30, z32, z40, z42, z46, z48, z54, z61,
      z63, z68, z73] using p22
  have z11 : v [2, 2, 2, 2, 2, 3, 3, 4] = 0 := by
    simpa [z7, z14, z15, z22, z30, z32, z40, z42, z48, z54, z61, z63,
      z68, z73] using p11
  have z34 : v [2, 2, 3, 4, 6] = 0 := by
    simpa [z7, z14, z15, z17, z30, z32, z40, z46, z47, z48, z54, z61,
      z63, z68, z73] using p34
  have z6 := p6
  have z71 : v [4, 10] = 0 := by
    simpa [z6] using p71
  have z56 : v [3, 3, 3, 3, 3, 3] = 0 := by
    simpa [z6, z7, z15, z30, z40, z54, z61, z63, z68, z71, z73] using p56
  have z35 : v [2, 2, 3, 5, 5] = 0 := by
    simpa [z6, z7, z15, z30, z40, z48, z54, z56, z61, z63, z68, z71,
      z73] using p35
  have z10 : v [2, 2, 2, 2, 2, 2, 7] = 0 := by
    simpa [z7, z15, z30, z35, z40, z48, z54, z56, z61, z63, z68, z71,
      z73] using p10
  have z50 : v [2, 4, 4, 6] = 0 := by
    simpa [z6, z7, z10, z14, z15, z30, z35, z40, z48, z54, z56, z61,
      z63, z68, z71, z73] using p50
  have z9 := p9
  have z52 : v [2, 4, 9] = 0 := by
    simpa [z7, z9, z15, z30, z35, z40, z48, z54, z56, z61, z63, z68,
      z71, z73] using p52
  have z38 : v [2, 2, 4, 8] = 0 := by
    simpa [z7, z9, z15, z30, z35, z40, z48, z52, z54, z56, z61, z63,
      z68, z71, z73] using p38
  have z27 : v [2, 2, 2, 4, 7] = 0 := by
    simpa [z7, z9, z14, z15, z30, z35, z40, z48, z52, z54, z56, z61,
      z63, z68, z71, z73] using p27
  have z19 : v [2, 2, 2, 2, 4, 6] = 0 := by
    simpa [z7, z9, z10, z14, z15, z27, z30, z35, z38, z40, z52, z54,
      z56, z61, z63, z68, z71, z73] using p19
  have z13 : v [2, 2, 2, 2, 2, 4, 5] = 0 := by
    simpa [z6, z7, z9, z10, z14, z15, z19, z27, z30, z35, z38, z40,
      z48, z52, z54, z56, z61, z63, z68, z71, z73] using p13
  have z45 : v [2, 3, 3, 8] = 0 := by
    simpa [z6, z7, z10, z14, z15, z30, z35, z40, z48, z54, z56, z61,
      z63, z68, z71, z73] using p45
  have z43 : v [2, 3, 3, 3, 6] = 0 := by
    simpa [z6, z7, z10, z14, z15, z30, z35, z40, z45, z48, z54, z56,
      z61, z63, z68, z71, z73] using p43
  have z49 : v [2, 3, 10] = 0 := by
    simpa [z6, z7, z10, z14, z15, z30, z35, z40, z43, z45, z48, z54,
      z56, z61, z63, z68, z71, z73] using p49
  have z36 : v [2, 2, 3, 9] = 0 := by
    simpa [z6, z7, z10, z14, z15, z30, z35, z40, z43, z45, z48, z49,
      z54, z56, z61, z63, z68, z71, z73] using p36
  have z25 : v [2, 2, 2, 3, 8] = 0 := by
    simpa [z6, z7, z10, z14, z15, z30, z35, z36, z43, z45, z48, z49,
      z56, z61, z63, z68, z71, z73] using p25
  have z18 : v [2, 2, 2, 2, 3, 7] = 0 := by
    simpa [z6, z7, z10, z14, z15, z25, z36, z43, z45, z48, z49, z56,
      z61, z63, z68, z71, z73] using p18
  have z8 : v [2, 2, 2, 2, 2, 2, 3, 5] = 0 := by
    simpa [z6, z7, z10, z14, z18, z25, z30, z35, z36, z43, z48, z49,
      z56, z61, z63, z68, z71, z73] using p8
  have z12 : v [2, 2, 2, 2, 2, 3, 6] = 0 := by
    simpa [z6, z7, z8, z10, z14, z15, z18, z25, z30, z36, z43, z45,
      z48, z49, z56, z61, z63, z68, z71, z73] using p12
  have z33 : v [2, 2, 3, 3, 7] = 0 := by
    simpa [z6, z7, z10, z14, z15, z45, z48, z56, z61, z63, z68, z71,
      z73] using p33
  have z23 : v [2, 2, 2, 3, 3, 6] = 0 := by
    simpa [z6, z7, z10, z14, z15, z33, z35, z43, z45, z48, z56, z61,
      z63, z68, z71, z73] using p23
  have z16 : v [2, 2, 2, 2, 3, 3, 5] = 0 := by
    simpa [z6, z7, z10, z14, z15, z23, z30, z33, z35, z43, z45, z48,
      z56, z61, z63, z68, z71, z73] using p16
  have z31 : v [2, 2, 3, 3, 3, 5] = 0 := by
    simpa [z6, z7, z10, z14, z15, z16, z23, z30, z33, z35, z43, z45,
      z48, z56, z61, z63, z68, z71, z73] using p31
  have z53 : v [2, 5, 8] = 0 := by
    simpa [z7, z15, z30, z35, z40, z48, z54, z56, z61, z63, z68, z71,
      z73] using p53
  have z39 : v [2, 2, 5, 7] = 0 := by
    simpa [z7, z15, z30, z35, z40, z48, z53, z54, z56, z61, z63, z68,
      z71, z73] using p39
  have z20 : v [2, 2, 2, 2, 5, 5] = 0 := by
    simpa [z7, z15, z30, z35, z39, z40, z48, z53, z54, z56, z61, z63,
      z68, z71, z73] using p20
  have z28 : v [2, 2, 2, 5, 6] = 0 := by
    simpa [z7, z15, z20, z30, z35, z39, z40, z48, z53, z54, z56, z61,
      z63, z68, z71, z73] using p28
  have z29 := p29
  have z4 : v [2, 2, 2, 2, 2, 2, 2, 2, 5] = 0 := by
    simpa [z6, z29] using p4
  have z21 : v [2, 2, 2, 2, 9] = 0 := by
    simpa [z4, z6, z29, z56, z61, z63, z68, z71, z73] using p21
  have z26 : v [2, 2, 2, 4, 4, 4] = 0 := by
    simpa [z4, z6, z10, z14, z21, z29, z56, z61, z63, z68, z71, z73] using p26
  have z51 : v [2, 4, 5, 5] = 0 := by
    simpa [z6, z10, z14, z21, z26, z29, z50, z56, z61, z63, z68, z71,
      z73] using p51
  have z37 : v [2, 2, 4, 4, 5] = 0 := by
    simpa [z4, z6, z10, z14, z21, z26, z29, z50, z51, z56, z61, z63,
      z68, z71, z73] using p37
  have z74 : v [6, 8] = 0 := by
    simpa [z71, z73] using p74
  have z75 : v [7, 7] = 0 := by
    simpa [z71, z73, z74] using p75
  have z62 : v [3, 3, 9] = 0 := by
    simpa [z56, z61, z63, z68, z71, z73, z74, z75] using p62
  have z60 : v [3, 3, 4, 6] = 0 := by
    simpa [z56, z61, z62, z63, z68, z71, z73, z74, z75] using p60
  have z64 : v [3, 4, 8] = 0 := by
    simpa [z56, z60, z61, z62, z63, z68, z71, z73, z74, z75] using p64
  have z57 : v [3, 3, 3, 3, 5] = 0 := by
    simpa [z56, z60, z61, z62, z63, z68, z71, z73, z74, z75] using p57
  have z69 : v [4, 4, 7] = 0 := by
    simpa [z56, z57, z62, z63, z68] using p69
  have z70 : v [4, 5, 6] = 0 := by
    simpa [z56, z57, z62, z63, z68, z69] using p70
  have z72 : v [5, 5, 5] = 0 := by
    simpa [z56, z57, z62, z63, z68, z69] using p72
  have z58 : v [3, 3, 3, 4, 4] = 0 := by
    simpa [z56, z60, z62, z68, z69, z71, z74, z75] using p58
  have z65 : v [3, 5, 7] = 0 := by
    simpa [z56, z57, z58, z61, z62, z63, z64, z68, z69] using p65
  have z66 : v [3, 6, 6] = 0 := by
    simpa [z58, z60, z62, z64, z68, z69] using p66
  have z59 : v [3, 3, 3, 7] = 0 := by
    simpa [z56, z62, z68, z69] using p59
  have z41 := p41
  have z67 := p67
  have z76 := p76
  have z55 := p55
  have z3 := p3
  have z2 := p2
  have z1 := p1
  have z0 := p0
  exact ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18,
      z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, z36,
      z37, z38, z39, z40, z41, z42, z43, z44, z45, z46, z47, z48, z49, z50, z51, z52, z53, z54,
      z55, z56, z57, z58, z59, z60, z61, z62, z63, z64, z65, z66, z67, z68, z69, z70, z71, z72,
      z73, z74, z75, z76⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis
