import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.LocalData
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses

/-! The BMZ half-shears of the ordinary quadrilaterals recover the exact
BC developed charts of the original old surface. The comparison keeps
the actual root normalization and every inner chart continuation. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Brownian.BC.Geometry Common VertexRoot SideDevelopment

/-- BMZ's outgoing angles in the literal order of the three BC sides. -/
def bmzOutgoingAngle (a b : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then Real.pi-a-b else if i = 1 then a else b

/-- The angles-only half-shear of BMZ Eq. (43), with the zero rule at a
white vertex. The length labels only change the boundary side pairing. -/
def bmzOpeningHalfShear (c : Code) (v : Vertex c) (j : Fin 3) : ℝ :=
  match vertexAngles c v with
  | none => 0
  | some ab => Real.log
      (Real.sin (bmzOutgoingAngle ab.1 ab.2 (j+1)) /
        Real.sin (bmzOutgoingAngle ab.1 ab.2 (j+2)))

/-- All three half-shears agree in the two actual angle conventions.
The common relative lambda gauge cancels at each internal vertex. -/
theorem vertex_centre_eq_bmz_opening_half_shear (c : Code) (hc : ValidCode c)
    (v : Vertex c) (j : Fin 3) :
    vertexCentre c v j = bmzOpeningHalfShear c v j := by
  cases h : vertexAngles c v with
  | none => simp only [vertexCentre,bmzOpeningHalfShear,h]
  | some ab =>
    obtain ⟨ha,hb,hab⟩ := vertexAngles_positive c hc v ab h
    let s := Real.sin (ab.1+ab.2)
    let scale := incomingLambda c v
    have hs : 0 < s := Real.sin_pos_of_mem_Ioo ⟨add_pos ha hb,hab⟩
    have hScale : 0 < scale := Real.exp_pos _
    have hComplement : Real.sin (Real.pi-ab.1-ab.2) = s := by
      rw [show Real.pi-ab.1-ab.2 = Real.pi-(ab.1+ab.2) by ring,Real.sin_pi_sub]
    have hSine (k : Fin 3) : 0 < Real.sin (bmzOutgoingAngle ab.1 ab.2 k) := by
      fin_cases k
      · simpa [bmzOutgoingAngle,hComplement] using hs
      · simpa [bmzOutgoingAngle] using Real.sin_pos_of_mem_Ioo ⟨ha,by linarith⟩
      · simpa [bmzOutgoingAngle] using Real.sin_pos_of_mem_Ioo ⟨hb,by linarith⟩
    have hLambda (k : Fin 3) : vertexLambdas c v k =
        (scale/s)*Real.sin (bmzOutgoingAngle ab.1 ab.2 k) := by
      have hSin : Real.sin (ab.1+ab.2) ≠ 0 := hs.ne'
      fin_cases k <;>
        simp [vertexLambdas,h,bmzOutgoingAngle,hComplement,scale,div_mul_eq_mul_div,s,hSin]
    rw [FiniteForestGeometry.vertexCentre_logRatio c v
      (fun k => (vertexLambdas_positive c hc v k).ne') j]
    simp only [bmzOpeningHalfShear,h,hLambda]
    have hGauge : scale/s ≠ 0 := (div_pos hScale hs).ne'
    rw [Real.log_mul hGauge (hSine (j+1)).ne',
      Real.log_mul hGauge (hSine (j+2)).ne',
      Real.log_div (hSine (j+1)).ne' (hSine (j+2)).ne']
    ring

/-- Every actual old developed step is the same angles-only BMZ step,
including the root-side continuation and all unchanged inner ribs. -/
theorem actual_developed_chart_step_eq_bmz (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (h : AdjacentSides (.inl t.val) v j w k) :
    R.geometry.atlas.chart w = R.geometry.atlas.chart v * developingStep j k
      (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k) := by
  rw [←vertex_centre_eq_bmz_opening_half_shear (.inl t.val) t.property v j,
    ←vertex_centre_eq_bmz_opening_half_shear (.inl t.val) t.property w k]
  exact chart_step R.geometry.atlas v w j k h

/-- A positive development with the ordinary BMZ steps has the original
old inner charts in its own root frame. The shared side maps are proved
throughout the actual finite tree. Its target side pairing is not used. -/
theorem match_original_inner_development_of_bmz_steps (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A : Vertex (.inl t.val) → PSL2)
    (hA : ∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), AdjacentSides (.inl t.val) v j w k →
      A w = A v * developingStep j k
        (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k)) :
    ∀ v, A v = A (rootVertex _) * R.geometry.atlas.chart v := by
  let root := A (rootVertex _)
  let D : DevelopingAtlas (.inl t.val) :=
    { chart := fun v => root⁻¹ * A v
      root_chart := inv_mul_cancel root
      edge_match := by
        intro v w j k r hvw
        let m := vertexCentre (.inl t.val) v j + vertexCentre (.inl t.val) w k
        have h := hA v w j k hvw
        rw [←vertex_centre_eq_bmz_opening_half_shear (.inl t.val) t.property v j,
          ←vertex_centre_eq_bmz_opening_half_shear (.inl t.val) t.property w k] at h
        change A w = A v * developingStep j k m at h
        change (root⁻¹ * A v) • sidePoint j r = (root⁻¹ * A w) • sidePoint k (m-r)
        rw [h,developingStep]
        simp only [mul_smul]
        rw [←seamMap_smul j k m r,inv_smul_smul] }
  intro v
  have h := congrFun (actual_charts_unique D R.geometry.atlas) v
  change root⁻¹ * A v = R.geometry.atlas.chart v at h
  rw [←h,mul_inv_cancel_left]

end WP.V5.Brownian.BC.OpeningHead
