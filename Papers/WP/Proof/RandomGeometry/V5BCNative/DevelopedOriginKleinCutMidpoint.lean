import Papers.WP.Proof.RandomGeometry.V5BCNative.CutMidpointProposal.Target
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCutCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinDualEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSignedDistance

/-! At every original finite cut midpoint, the two endpoint horocycles
attain the actual all-deck distance in the distinguished cusp. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry VertexRoot SideDevelopment CyclicReroot
open WP.V5.Local WP.V5.Local.Representation OriginCactusProposal CutMidpointProposal
open WP.V5.Task2.CriticalMoving.Joint

private theorem actual_finite_ordinary_seam_mem_dual_to_voronoi (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) (z : ℍ) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let G := finiteOriginKleinTileCorner t R (v,d)
    ∀ a b : Δ, originKleinPole (M a) = G j → originKleinPole (M b) = G (j+1) →
    (klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,d)) (finiteOriginKleinDualCenter t R (w,d)) →
      (M a • z).im = (M b • z).im ∧ ∀ e : Δ, (M e • z).im ≤ (M a • z).im) := by
  intro Δ i C M G a b ha hb
  let S := finiteOriginKleinChart t R v
  let T := finiteOriginKleinChart t R w
  let H := finiteOriginKleinTileCorner t R (w,d)
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let Q := finiteOriginKleinAtlasPlane t R (w,d)
  let p := finiteOriginKleinDualCenter t R (v,d)
  let q := finiteOriginKleinDualCenter t R (w,d)
  let W := finiteOriginKleinWeight t R
  let Z := kleinDenom z/z.im
  have hZ : 0 < Z := div_pos (kleinDenom_pos z) z.im_pos
  obtain ⟨hp,hP,_⟩ := actual_finite_atlas_plane_eq_dual_support t R (v,d)
  obtain ⟨hq,hQ,_⟩ := actual_finite_atlas_plane_eq_dual_support t R (w,d)
  change 0 < P 0 at hp
  change 0 < Q 0 at hq
  have hPx (x : ℂ) : P x = kleinPhysicalSupport p (P 0) x := congrFun hP x
  have hQx (x : ℂ) : Q x = kleinPhysicalSupport q (Q 0) x := congrFun hQ x
  have hS := finiteOriginKleinChart_mk t R v
  have hT := finiteOriginKleinChart_mk t R w
  have hAdj := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T
    (d:SL(2,ℝ)) hS hT
  have h₀ : G j = H (k+1) := hAdj.1
  have h₁ : G (j+1) = H k := hAdj.2.1
  have hValP (m : Fin 3) : P (G m) = W (G m) := finiteOriginKleinTilePlane_eval t R _ m
  have hValQ (m : Fin 3) : Q (H m) = W (H m) := finiteOriginKleinTilePlane_eval t R _ m
  have hWeight (e : Δ) : W (originKleinPole (M e)) = originKleinDecoration (M e) :=
    finiteOriginKleinWeight_at_site t R e
  have hVal (e : Δ) (m n : Fin 3) (he : originKleinPole (M e) = G m) (hf : G m = H n) :
      P (originKleinPole (M e)) = originKleinDecoration (M e) ∧
        Q (originKleinPole (M e)) = originKleinDecoration (M e) := by
    constructor
    · rw [he,hValP,←he,hWeight]
    · rw [he,hf,hValQ,←hf,←he,hWeight]
  have hVa := hVal a j (k+1) ha h₀
  have hVb := hVal b (j+1) k hb h₁
  change klein z ∈ segment ℝ p q → _
  intro hz
  obtain ⟨c,hc,s,t',hs,ht,hst,hMix⟩ := (kleinPhysicalSupport_convex_center p q (klein z) hp hq).mp hz
  let δ := Z/c
  have hδ : 0 < δ := div_pos hZ hc
  have hScale : Z/δ = c := by dsimp only [δ]; field_simp [hZ.ne',hc.ne']
  have he (x : ℂ) : originKleinSupportPlane z δ x = s*P x+t'*Q x := by
    rw [originKleinSupportPlane_eq_physical,show (kleinDenom z/z.im)/δ = c from hScale,hMix]
    rw [←hPx x,←hQx x]
  have hTie (e : Δ) (hP' : P (originKleinPole (M e)) = originKleinDecoration (M e))
      (hQ' : Q (originKleinPole (M e)) = originKleinDecoration (M e)) :
      1/(M e • z).im = δ :=
    (originKleinSupportPlane_eq_decoration_iff (M e) z hδ).mp (by rw [he,hP',hQ',←add_mul,hst,one_mul])
  have hab := hTie a hVa.1 hVa.2
  have hbb := hTie b hVb.1 hVb.2
  refine ⟨inv_injective (by simpa only [one_div] using hab.trans hbb.symm),fun e => ?_⟩
  have ep := actual_origin_klein_deck_le_atlas_plane_all t R (v,d) e
  have eq := actual_origin_klein_deck_le_atlas_plane_all t R (w,d) e
  have hle := add_le_add (mul_le_mul_of_nonneg_left ep hs) (mul_le_mul_of_nonneg_left eq ht)
  rw [←add_mul,hst,one_mul,←he] at hle
  have hRec := (originKleinDecoration_le_support_iff (M e) z hδ).mp hle
  rw [←hab] at hRec
  by_contra! h'
  exact hRec.not_gt (one_div_lt_one_div_of_lt (UpperHalfPlane.im_pos _) h')

private theorem actual_origin_corner_site_and_height (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1, by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let Δ := R.cusps.lift.group
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let M (a : Δ) := A⁻¹*((a⁻¹ : Δ) : SL(2,ℝ))
    ∃ a : Δ,
      originKleinPole (M a) = finiteOriginKleinTileCorner t R (v,(1 : Δ)) j ∧
      ∀ z : ℍ, 1/(M a • z).im = cubicOriginHeight L j /
        (((R.geometry.atlas.chart v)*cubicOriginFrame j)⁻¹ • z).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro i A Δ L M
  obtain ⟨S,a,hS,hPole,hDec⟩ := actual_finite_origin_site_klein_corner t R v j hj
  let B := finiteOriginKleinChart t R v
  have hSB : (QuotientGroup.mk S : PSL2) = QuotientGroup.mk (B*triangleCornerSL j) := by
    rw [QuotientGroup.mk_mul, finiteOriginKleinChart_mk, triangleCornerSL_mk]
    exact hS
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by norm_num [mem_closedBall,dist_eq_norm]
  have hp : originKleinPole (M a) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I := hPole
  have hPoleTile : originKleinPole (M a) = finiteOriginKleinTileCorner t R (v,(1 : Δ)) j := by
    rw [hp, slKleinAction_eq_of_mk_eq_closed S (B*triangleCornerSL j) hSB hI,
      slKleinAction_mul_closed _ _ hI, triangleCornerSL_klein_I]
    change _ = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((1 : Δ) : SL(2,ℝ))*B)) _
    rw [Subgroup.coe_one,one_mul]
  refine ⟨a,hPoleTile,fun z => ?_⟩
  have hScale : originKleinDecoration S⁻¹ = cubicOriginHeight L j * originKleinDecoration (M a) := hDec
  have hPos : 0 < cubicOriginHeight L j := by
    have hL (k : Fin 3) : 0 < L k := mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (vertexLambdas_positive (.inl t.val) t.property v k)
    have h₀ := hL 0
    have h₁ := hL 1
    have h₂ := hL 2
    fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  have hSact : (S⁻¹ • z).im = (((R.geometry.atlas.chart v)*cubicOriginFrame j)⁻¹ • z).im := by
    rw [← mk_smul, QuotientGroup.mk_inv, hS]
  have hP : originKleinPole S⁻¹ = originKleinPole (M a) := by
    rw [originKleinPole_eq_actual_ideal_point, inv_inv, hp]
  rw [← hSact, show cubicOriginHeight L j / (S⁻¹ • z).im =
    cubicOriginHeight L j * (1 / (S⁻¹ • z).im) by ring]
  rw [origin_horocycle_inverse_height_klein (M a) z,
    origin_horocycle_inverse_height_klein S⁻¹ z, hP, hScale]
  field_simp [hPos.ne', (originKleinDecoration_pos (M a)).ne']

private theorem actual_cut_side_centre_scale (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) (j : Fin 3) (hLeafSide : IsLeaf (.inl t.val) v → j = 0) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    sideCentre (fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k) j =
      vertexCentre (.inl t.val) v j := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  rw [show (fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k) =
    scaleTriple (finiteOriginScale t.val) (vertexLambdas (.inl t.val) v) from rfl,
      sideCentre_scale _ _ (OriginLevelDictionary.actual_finiteOriginScale_positive t)
        (vertexLambdas_positive (.inl t.val) t.property v)]
  cases hv : vertexAngles (.inl t.val) v with
  | none =>
    have hj := hLeafSide hv
    simp [hj,vertexCentre,sideCentre,horocycleData,vertexLambdas,hv]
  | some ab => simp only [vertexCentre,hv]

private theorem actual_adjacent_cut_midpoint_signed_distance
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k)
    (hV : NonobtuseHalf (.inl t.val) v j) (hW : NonobtuseHalf (.inl t.val) w k) :
    finiteSignedOriginDistance t.val R
      (pieceMap (.inl t.val) R.geometry.regular.metric v
        (triangleSide j (vertexCentre (.inl t.val) v j))) = physicalSideLevel t.val R v j := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let Δ := R.cusps.lift.group
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (a : Δ) := A⁻¹*((a⁻¹ : Δ) : SL(2,ℝ))
  let c := vertexCentre (.inl t.val) v j
  let e := vertexCentre (.inl t.val) w k
  let x := pieceMap (.inl t.val) R.geometry.regular.metric v (triangleSide j c)
  let B := finiteOriginKleinChart t R v
  let z := B • sidePoint j c
  let L : LambdaTriple := fun l => finiteOriginScale t.val * vertexLambdas (.inl t.val) w l
  have hk : k = 0 := hSide.1
  have hNe₁ : k+1 ≠ 2 := by rw [hk]; decide
  have hNe₀ : k ≠ 2 := by rw [hk]; decide
  obtain ⟨a,haPole,haHeight⟩ := actual_origin_corner_site_and_height t R w (k+1) (.inl hNe₁)
  obtain ⟨b,hbPole,_⟩ := actual_origin_corner_site_and_height t R w k (.inl hNe₀)
  have hAtlas := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide B
    (finiteOriginKleinChart t R w) ((1 : Δ) : SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have ha : originKleinPole (M a) = finiteOriginKleinTileCorner t R (v,(1 : Δ)) j :=
    haPole.trans hAtlas.1.symm
  have hb : originKleinPole (M b) = finiteOriginKleinTileCorner t R (v,(1 : Δ)) (j+1) :=
    hbPole.trans hAtlas.2.1.symm
  have hSeg := actual_cut_side_midpoint_mem_dual_segment t R v w j k hSide hV hW (1 : Δ)
  change klein ((((1 : Δ) : SL(2,ℝ))*B) • sidePoint j c) ∈ _ at hSeg
  rw [Subgroup.coe_one,one_mul] at hSeg
  have hMax := actual_finite_ordinary_seam_mem_dual_to_voronoi t R v w j k hSide (1 : Δ) z
    a b ha hb hSeg
  let u := M a • z
  have hu : u ∈ originHeightCell Δ A := by
    intro g
    have hComp : inFrame A (g : SL(2,ℝ)) * M a = M (a*g⁻¹) := by
      simp only [inFrame,M,Subgroup.coe_inv,Subgroup.coe_mul]
      group
    change (inFrame A (g : SL(2,ℝ)) • (M a • z)).im ≤ _
    rw [← mul_smul,hComp]
    exact hMax.2 (a*g⁻¹)
  have hz₀ : z = R.geometry.atlas.chart v • sidePoint j c := by
    change B • sidePoint j c = _
    rw [←mk_smul,finiteOriginKleinChart_mk]
  have hz₁ : z = R.geometry.atlas.chart w • sidePoint k e := by
    rw [hz₀, R.geometry.atlas.edge_match v w j k c hSide]
    congr 2
    dsimp only [c,e]
    ring
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  have hzProj : R.geometry.isometry x = projection Γ ((QuotientGroup.mk A : PSL2) • u) := by
    rw [R.geometry.onPieces v (triangleSide j c)]
    change projection Γ (R.geometry.atlas.chart v • sidePoint j c) =
      projection Γ ((QuotientGroup.mk A : PSL2) • u)
    have hAu : A • u = (a⁻¹ : Δ) • z := by
      change A • ((A⁻¹*((a⁻¹ : Δ) : SL(2,ℝ))) • z) = _
      rw [mul_smul,smul_inv_smul]
      rfl
    rw [mk_smul,hAu,← hz₀]
    change projection Γ z = projection Γ (((a⁻¹ : Δ) : SL(2,ℝ)) • z)
    rw [← lift_action Γ R.cusps.lift a⁻¹ z]
    exact (projection_smul Γ (R.cusps.lift.equivalence a⁻¹) z).symm
  have hL (l : Fin 3) : 0 < L l := mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
    (vertexLambdas_positive (.inl t.val) t.property w l)
  have hE := actual_cut_side_centre_scale t R w k (fun _ => hk)
  have hLocal := (cubicOriginHeight_side_levels L hL k e).2
  change cubicOriginHeight L (k+1) / ((cubicOriginFrame (k+1))⁻¹ • sidePoint k e).im =
    L k / Real.sqrt 2 * Real.exp (sideCentre L k-e) at hLocal
  rw [show sideCentre L k = e from hE, sub_self, Real.exp_zero, mul_one] at hLocal
  have hHeight : 1/u.im = L k / Real.sqrt 2 := by
    change 1/(M a • z).im = _
    rw [haHeight z,hz₁,mul_inv_rev,mul_smul,inv_smul_smul]
    exact hLocal
  rw [actual_finiteSignedOriginDistance_eq_log_height t R x u hu hzProj, ←Real.log_inv,
    ←one_div, hHeight]
  change Real.log (L k / Real.sqrt 2) = Real.log
    (finiteOriginScale t.val * vertexLambdas (.inl t.val) v j / Real.sqrt 2)
  rw [show L k = finiteOriginScale t.val * vertexLambdas (.inl t.val) v j by
    dsimp only [L]
    rw [actual_AdjacentSides_lambda (.inl t.val) t.property v j w k hSide]]

/-- The original signed nearest-origin distance at a cut midpoint agrees
with the signed physical level on either named side of the cut. -/
theorem actual_finite_cut_midpoint_signed_distance : PriorFiniteCutMidpointTarget := by
  intro t R v w j k hCut
  rcases hCut with ⟨hSide | hSide,hv,hw⟩
  · exact actual_adjacent_cut_midpoint_signed_distance t R v w j k hSide hv hw
  · let c := vertexCentre (.inl t.val) v j
    let e := vertexCentre (.inl t.val) w k
    let x := pieceMap (.inl t.val) R.geometry.regular.metric v (triangleSide j c)
    let y := pieceMap (.inl t.val) R.geometry.regular.metric w (triangleSide k e)
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
    have hX : x = y := by
      dsimp only [x,y]
      apply R.geometry.isometry.injective
      rw [R.geometry.onPieces v (triangleSide j c), R.geometry.onPieces w (triangleSide k e)]
      have h := R.geometry.atlas.edge_match w v k j e hSide
      change R.geometry.atlas.chart w • sidePoint k e =
        R.geometry.atlas.chart v • sidePoint j (e+c-e) at h
      rw [show e+c-e = c by ring] at h
      exact congrArg (projection (actualGroup R.geometry.atlas R.geometry.holonomy)) h.symm
    change finiteSignedOriginDistance t.val R x = physicalSideLevel t.val R v j
    rw [hX, actual_adjacent_cut_midpoint_signed_distance t R w v k j hSide hw hv]
    let := R.verticesFinite
    let := Fintype.ofFinite (Vertex (.inl t.val))
    change Real.log (finiteOriginScale t.val * vertexLambdas (.inl t.val) w k / Real.sqrt 2) = _
    rw [actual_AdjacentSides_lambda (.inl t.val) t.property w k v j hSide]
    rfl

end WP.V5.Brownian.BC
