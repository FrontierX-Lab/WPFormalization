import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinPlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.HeadLambdas
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSeamDistance

/-! The actual equilevel point of a cubic is read directly from the
original chart angles, without normalization by a cusp chart. -/
noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut CyclicReroot StarPrefixCarrier DecorationPath RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation SideDevelopment

def graftAngles (g : GraftedData) : GraftVertex g → Option (ℝ × ℝ) :=
  Sum.elim (fun i => vertexAngles (patchCode g) (patchVertex g i))
    (fun a => vertexAngles (g.children a.1) a.2.val)

theorem graftLeaf_iff_angles_none (g : GraftedData) (v : GraftVertex g) :
    graftLeaf g v ↔ graftAngles g v = none := by cases v <;> rfl

theorem graftAngles_positive (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g)
    (ab : ℝ × ℝ) (h : graftAngles g v = some ab) :
    0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < Real.pi := by
  rcases v with i | ⟨p,u⟩
  · exact vertexAngles_positive _ hP _ _ h
  · exact vertexAngles_positive _ (hC p) _ _ h

theorem graftLambdas_head (g : GraftedData) (v : GraftVertex g) (ab : ℝ × ℝ)
    (h : graftAngles g v = some ab) (i : Fin 3) :
    graftLambdas g v i = graftLambdas g v 0 * headLambdas ab i := by
  rcases v with a | ⟨p,u⟩
  · change vertexLambdas (patchCode g) (patchVertex g a) i = _ * _
    rw [actual_vertexLambdas_head _ _ _ h i]
    change _ = vertexLambdas (patchCode g) (patchVertex g a) 0 * _
    rw [vertexLambdas_zero]
  · change incomingLambda (patchCode g) (blackStub g p) * vertexLambdas (g.children p) u.val i =
      (incomingLambda (patchCode g) (blackStub g p) * vertexLambdas (g.children p) u.val 0) * _
    rw [actual_vertexLambdas_head _ _ _ h i,vertexLambdas_zero,mul_assoc]

private theorem graft_cubic_corner_geometry (α β : ℝ) (h₁ : 0 < α) (h₂ : 0 < β)
    (hSum : α + β < Real.pi) :
    let p := Real.sin α / Real.sin (α + β)
    let q := Real.sin β / Real.sin (α + β)
    let x := p * Real.cos β
    let y := p * Real.sin β
    0 < y ∧ x^2+y^2 = p^2 ∧ (x-1)^2+y^2 = q^2 := by
  intro p q x y
  have ha := Real.sin_pos_of_mem_Ioo ⟨h₁,by linarith only [h₂,hSum]⟩
  have hb := Real.sin_pos_of_mem_Ioo ⟨h₂,by linarith only [h₁,hSum]⟩
  have hs := Real.sin_pos_of_mem_Ioo ⟨add_pos h₁ h₂,hSum⟩
  have hy : 0 < y := mul_pos (div_pos ha hs) hb
  have h₀ : x^2+y^2 = p^2 := by
    dsimp only [x,y]
    rw [mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hRe : x-1 = -(Real.cos α*Real.sin β)/Real.sin (α + β) := by
    dsimp only [x,p]
    field_simp [hs.ne']
    rw [Real.sin_add]
    ring
  have h₃ : (x-1)^2+y^2 = q^2 := by
    rw [hRe]
    dsimp only [y,p,q]
    have he := Real.cos_sq_add_sin_sq α
    let hb' := Real.sin β
    let hAc := Real.cos α
    let hAs := Real.sin α
    let hDen := Real.sin (α + β)
    change (-(hAc*hb')/hDen)^2 + (hAs/hDen*hb')^2 = (hb'/hDen)^2
    calc
      _ = (hAc^2+hAs^2)*(hb'/hDen)^2 := by ring
      _ = _ := by rw [he,one_mul]
  exact ⟨hy,h₀,h₃⟩


/-- All three physical reciprocal heights are equal at the actual
cubic center in its original model chart. -/
theorem exists_actual_graft_cubic_center (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g)
    (ab : ℝ × ℝ) (h : graftAngles g v = some ab) :
    let p := Real.sin ab.1 / Real.sin (ab.1 + ab.2)
    ∃ z : ℍ, z.re = p * Real.cos ab.2 ∧ z.im = p * Real.sin ab.2 ∧
      ∀ i : Fin 3, graftCornerInverseHeight g v i z = graftCornerInverseHeight g v 2 z := by
  intro p
  let q := Real.sin ab.2 / Real.sin (ab.1 + ab.2)
  obtain ⟨ha,hb,hab⟩ := graftAngles_positive g hP hC v ab h
  have hZ := graft_cubic_corner_geometry ab.1 ab.2 ha hb hab
  let z : ℍ := ⟨⟨p * Real.cos ab.2,p * Real.sin ab.2⟩,hZ.1⟩
  let L := graftLambdas g v
  let d := horocycleData L
  have hL (i : Fin 3) : 0 < L i := graftLambdas_positive g hP hC v i
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hP' : L 1/L 0 = p := by
    change graftLambdas g v 1 / L 0 = p
    rw [graftLambdas_head g v ab h 1]
    change L 0 * p / L 0 = p
    field_simp [h0.ne']
  have hQ : L 2/L 0 = q := by
    change graftLambdas g v 2 / L 0 = q
    rw [graftLambdas_head g v ab h 2]
    change L 0 * q / L 0 = q
    field_simp [h0.ne']
  have hD₀ : d.1*d.2.2 = p^2 := by
    rw [←hP']
    dsimp only [d,horocycleData]
    field_simp [h0.ne',h1.ne',h2.ne',(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  have hD₁ : d.2.1*d.2.2 = q^2 := by
    rw [←hQ]
    dsimp only [d,horocycleData]
    field_simp [h0.ne',h1.ne',h2.ne',(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  have hRat := cubicOriginHeight_model_ratios L hL z
  have hD0 : 0 < d.1 := by dsimp only [d,horocycleData]; positivity
  have hD1 : 0 < d.2.1 := by dsimp only [d,horocycleData]; positivity
  refine ⟨z,rfl,rfl,?_⟩
  intro i
  unfold graftCornerInverseHeight
  fin_cases i
  · change cubicOriginHeight L 0 / ((cubicOriginFrame 0)⁻¹ • z).im = _
    rw [hRat.1,hRat.2.2,show z.re^2+z.im^2 = p^2 from hZ.2.1,←hD₀]
    change d.1 * d.2.2 / (d.1 * z.im) = d.2.2 / z.im
    field_simp [hD0.ne',z.im_pos.ne']
  · change cubicOriginHeight L 1 / ((cubicOriginFrame 1)⁻¹ • z).im = _
    rw [hRat.2.1,hRat.2.2,show (z.re-1)^2+z.im^2 = q^2 from hZ.2.2,←hD₁]
    change d.2.1 * d.2.2 / (d.2.1 * z.im) = d.2.2 / z.im
    field_simp [hD1.ne',z.im_pos.ne']
  · rfl

/-- The exact graft center in either end's calibrated ordinary seam
frame has the original angle and radius. -/
theorem actual_graft_cubic_center_in_seam (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g)
    (ab : ℝ × ℝ) (h : graftAngles g v = some ab) (z : ℍ)
    (hre : z.re = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.cos ab.2)
    (him : z.im = (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) * Real.sin ab.2) (j : Fin 3) :
    let θ := cubicSeamOppositeAngle ab j
    let ρ := Real.exp (-graftCentre g v j)
    let W := (sideFrame j)⁻¹ • z
    W.re = ρ*Real.cos θ ∧ W.im = ρ*Real.sin θ := by
  obtain ⟨h₁,h₂,hSum⟩ := graftAngles_positive g hP hC v ab h
  have hv : ¬graftLeaf g v := by
    rw [graftLeaf_iff_angles_none,h]
    simp
  apply cubic_center_in_seam_frame (graftLambdas g v) (graftLambdas_positive g hP hC v)
    (graftCentre g v) (graftCubic_sideCentre g hC v hv) ab h₁ h₂ hSum _ _ z hre him j
  · exact graftLambdas_head g v ab h 1
  · exact graftLambdas_head g v ab h 2

end WP.V5.Brownian.BC.GraftDeterministic
