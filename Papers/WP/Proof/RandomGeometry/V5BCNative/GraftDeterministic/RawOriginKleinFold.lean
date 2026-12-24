import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinTiles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasSide
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldPlane

/-! The genuine affine plane of the actual folded leaf has its zero
at the separate ideal cusp and is invariant under its vertical period. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath StarPrefixCarrier RootForestGeometry CanonicalGraftAtlas
open CyclicReroot GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicMargulis

private theorem folded_weight_interpolant (s : ℝ) (q : ℂ) :
    kleinTrianglePlane (-Complex.I) 1 Complex.I (2*s) s 0 q = s*(1-q.im) := by
  norm_num [kleinTrianglePlane,orient,cross]
  ring

/-- The actual folded plane in any lift is the null plane with its zero
at the original undecorated puncture. -/
theorem graftOriginKleinPlane_folded (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : graftLeaf g v)
    (B : SL(2, ℝ)) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    let L := graftLambdas g v
    let s := (horocycleData L).1
    let A := Matrix.SpecialLinearGroup.mapGL ℝ B
    kleinActionDenom A q * graftOriginKleinPlane g v B (kleinAction A q) = 2*(s*(1-q.im)) := by
  intro L s A
  let p := triangleKleinCorner
  let G := kleinAction A
  let D := kleinActionDenom A
  have hL (i : Fin 3) : 0 < L i := graftLambdas_positive g hP hC v i
  have hConst (i : Fin 3) : L i = L 0 := graftLambdas_leaf_constant g v hv i
  have he (i : Fin 3) (hi : i ≠ 2) : cubicOriginHeight L i = s⁻¹ := by
    fin_cases i
    · rfl
    · change cubicOriginHeight L 1 = s⁻¹
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp [cubicOriginHeight,s,horocycleData,h10,hConst]
    · exact (hi rfl).elim
  have hbase (i : Fin 3) (hi : i ≠ 2) :
      graftOriginKleinWeight g v B i = 2*((if i = 1 then 1 else 2)*s)/D (p i) := by
    classical
    have hNot : ¬(i = 2 ∧ graftLeaf g v) := fun h => hi h.1
    have hD : D (p i) ≠ 0 := (kleinActionDenom_pos_closed A _ (triangleKleinCorner_norm i).le).ne'
    have hK := originKleinDecoration_precompose B (triangleCornerSL i)⁻¹
    rw [show originKleinPole (triangleCornerSL i)⁻¹ = p i by
      rw [originKleinPole_eq_actual_ideal_point,inv_inv,triangleCornerSL_klein_I],
      ←mul_inv_rev,triangleCornerSL_inv_decoration] at hK
    change D (p i) * originKleinDecoration (B*triangleCornerSL i)⁻¹ = _ at hK
    rw [graftOriginKleinWeight,ite_eq_right hNot,he i hi,div_inv_eq_mul]
    apply (eq_div_iff hD).mpr
    rw [show originKleinDecoration (B*triangleCornerSL i)⁻¹*s*D (p i) =
      (D (p i)*originKleinDecoration (B*triangleCornerSL i)⁻¹)*s by ring,hK]
    ring
  have h0 := hbase 0 (by decide)
  have h1 := hbase 1 (by decide)
  norm_num at h0 h1
  change graftOriginKleinWeight g v B 0 = 2*(2*s)/D (p 0) at h0
  change graftOriginKleinWeight g v B 1 = 2*s/D (p 1) at h1
  have h2 : graftOriginKleinWeight g v B 2 = 2*0/D (p 2) := by
    classical
    simp [graftOriginKleinWeight,hv]
  have hOcc : orient (p 0) (p 1) (p 2) ≠ 0 := by norm_num [p,triangleKleinCorner,orient,cross]
  change D q * kleinTrianglePlane (G (p 0)) (G (p 1)) (G (p 2))
    (graftOriginKleinWeight g v B 0) (graftOriginKleinWeight g v B 1)
    (graftOriginKleinWeight g v B 2) (G q) = _
  rw [h0,h1,h2,kleinTrianglePlane_transport _ _ _ _ _
    (triangleKleinCorner_norm 0).le (triangleKleinCorner_norm 1).le
    (triangleKleinCorner_norm 2).le hq hOcc]
  congr 1
  exact folded_weight_interpolant s q

/-- The true folded plane reads the inverse imaginary height of that
actual developed folded frame. -/
theorem graftOriginKleinPlane_folded_at_point (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : graftLeaf g v)
    (B : SL(2, ℝ)) (z : ℍ) :
    let L := graftLambdas g v
    graftOriginKleinPlane g v B (klein z) =
      2*(horocycleData L).1*z.im/(kleinDenom z*(B⁻¹ • z).im) := by
  intro L
  let s := (horocycleData L).1
  let A := Matrix.SpecialLinearGroup.mapGL ℝ B
  let w := B⁻¹ • z
  have hz : A • w = z := by
    change B • (B⁻¹ • z) = z
    exact smul_inv_smul B z
  have hk : kleinAction A (klein w) = klein z := by rw [kleinAction_klein,hz]
  have hq : ‖klein w‖ ≤ 1 := (klein_norm_lt_one w).le
  have hTransform := graftOriginKleinPlane_folded g hP hC v hv B (klein w) hq
  change kleinActionDenom A (klein w) *
    graftOriginKleinPlane g v B (kleinAction A (klein w)) = 2*(s*(1-(klein w).im))
    at hTransform
  have hC : 1-(klein w).im = 2/kleinDenom w := by
    change 1-(w.re^2+w.im^2-1)/kleinDenom w = _
    field_simp [(kleinDenom_pos w).ne']
    dsimp only [kleinDenom]
    ring
  have hE := (mobiusEnergy_pos A w).ne'
  have hW := (kleinDenom_pos w).ne'
  rw [hk,kleinActionDenom_klein,hC] at hTransform
  have he : graftOriginKleinPlane g v B (klein z) = 2*s/mobiusEnergy A w := by
    field_simp [hE]
    field_simp [hW] at hTransform
    linarith only [hTransform]
  have hD := UpperHalfPlane.normSq_denom_pos A w.im_ne_zero
  have hzD := kleinDenom_smul A w
  have hzI := UpperHalfPlane.im_smul_eq_div_normSq A w
  have hDet : A.det.val = 1 := B.det_coe
  rw [hz,hDet,abs_one,one_mul] at hzI
  rw [hz] at hzD
  rw [he]
  change 2*s/mobiusEnergy A w = 2*s*z.im/(kleinDenom z*w.im)
  rw [hzD,hzI]
  field_simp [hD.ne',hE,w.im_pos.ne']


/-- The ordinary physical vertical period of a leaf preserves its
actual null plane. -/
theorem graftOriginKleinPlane_fold_period (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : graftLeaf g v)
    (B C : SL(2, ℝ)) (n : ℤ)
    (hFrame : (QuotientGroup.mk C : PSL2) = QuotientGroup.mk (B*leafTranslationSL^n)) :
    EqOn (graftOriginKleinPlane g v B) (graftOriginKleinPlane g v C) (ball (0 : ℂ) 1) := by
  have hPow : (QuotientGroup.mk (leafTranslationSL^n) : PSL2) = leafTranslation^n :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_zpow leafTranslationSL n
  let K : Subgroup PSL2 := {
    carrier := {g | ∀ z : ℍ, (g • z).im = z.im}
    one_mem' := by intro z; rw [one_smul]
    mul_mem' := by intro a b ha hb z; rw [mul_smul,ha,hb]
    inv_mem' := by
      intro a ha z
      have h := ha (a⁻¹ • z)
      rw [smul_inv_smul] at h
      exact h.symm }
  have hBase : leafTranslation ∈ K := by
    intro z
    change (unipotent 1 • z).im = z.im
    rw [unipotent_smul,UpperHalfPlane.vadd_im]
  have hAction (m : ℤ) (z : ℍ) : (leafTranslation^m • z).im = z.im :=
    (K.zpow_mem hBase m) z
  have hSame (z : ℍ) : (C⁻¹ • z).im = (B⁻¹ • z).im := by
    rw [←mk_smul C⁻¹,QuotientGroup.mk_inv,hFrame,QuotientGroup.mk_mul,
      hPow,mul_inv_rev,mul_smul,←zpow_neg,hAction,←QuotientGroup.mk_inv,mk_smul]
  intro q hq
  have h : ‖q‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hq
  let z : ℍ := ⟨inverseKlein q,inverseKlein_im_pos q h⟩
  have hz : klein z = q := klein_inverseKlein q h
  rw [←hz,graftOriginKleinPlane_folded_at_point g hP hC v hv B z,
    graftOriginKleinPlane_folded_at_point g hP hC v hv C z,hSame z]

/-- The vertically folded partner is an actual deck neighbor. -/
theorem graftKleinLeaf_neighbor_period (g : GraftedData) (v : GraftVertex g)
    (hv : graftLeaf g v) (d : Deck (canonicalGraftGroup g)) (n : ℤ) :
    ∃ e : Deck (canonicalGraftGroup g),
      (QuotientGroup.mk (graftKleinChart g (v,e)) : PSL2) =
        QuotientGroup.mk (graftKleinChart g (v,d) * leafTranslationSL^n) := by
  let D := canonicalGraftAtlas g
  let a : Deck (canonicalGraftGroup g) :=
    ⟨graftFoldGenerator D v, Subgroup.subset_closure ⟨v,hv,rfl⟩⟩
  refine ⟨d*a^n,?_⟩
  have hPow : (QuotientGroup.mk (leafTranslationSL^n) : PSL2) = leafTranslation^n :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_zpow leafTranslationSL n
  rw [graftKleinChart_mk,QuotientGroup.mk_mul,graftKleinChart_mk,hPow,
    Subgroup.coe_mul,Subgroup.coe_zpow]
  change ((d : PSL2) * (D.chart v * leafTranslation * (D.chart v)⁻¹)^n) * D.chart v = _
  rw [conj_zpow]
  dsimp only [D]
  group

/-- The original folded plane is positive on the closed disk away
from its separate ideal puncture. -/
theorem graftOriginKleinPlane_folded_pos (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : graftLeaf g v)
    (B : SL(2, ℝ)) (q : ℂ) (hq : q ∈ closedBall (0 : ℂ) 1) (hNe : q ≠ graftKleinCorner B 2) :
    0 < graftOriginKleinPlane g v B q := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  let u := kleinAction G⁻¹ q
  have hu : u ∈ Metric.closedBall (0 : ℂ) 1 := kleinAction_maps_closedDisk G⁻¹ hq
  have huNorm : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have huG : kleinAction G u = q := by simpa only [inv_inv] using kleinAction_inv_closedDisk G⁻¹ hq
  have huNe : u ≠ Complex.I := by
    intro he
    exact hNe (by rw [← huG, he]; rfl)
  have huIm : u.im < 1 := by
    have hle := (Complex.abs_im_le_norm u).trans huNorm
    have hReIm := (Complex.sq_norm u).symm
    rw [Complex.normSq_apply] at hReIm
    by_contra! hh
    have hEq : u.im = 1 := le_antisymm (le_trans (le_abs_self _) hle) hh
    have hSq : ‖u‖ ^ 2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) huNorm 2
    have hr : u.re = 0 := by
      by_contra h
      nlinarith only [hSq, hReIm, hEq, sq_pos_of_ne_zero h]
    exact huNe (Complex.ext hr hEq)
  have h := graftOriginKleinPlane_folded g hP hC v hv B u huNorm
  dsimp only at h
  change kleinActionDenom G u * graftOriginKleinPlane g v B (kleinAction G u) =
    2 * ((horocycleData (graftLambdas g v)).1 * (1-u.im)) at h
  rw [huG] at h
  have hL := graftLambdas_positive g hP hC v
  have hs : 0 < (horocycleData (graftLambdas g v)).1 := by
    have h₀ := hL 0
    have h₁ := hL 1
    have h₂ := hL 2
    simp only [horocycleData]
    positivity
  exact (mul_pos_iff_of_pos_left (kleinActionDenom_pos_closed G u huNorm)).mp
    (h ▸ mul_pos (by norm_num) (mul_pos hs (sub_pos.mpr huIm)))

end WP.V5.Brownian.BC.GraftDeterministic
