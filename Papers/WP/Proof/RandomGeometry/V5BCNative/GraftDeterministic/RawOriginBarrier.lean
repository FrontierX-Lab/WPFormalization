import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginPotential
import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.FiniteBarrier

/-! The actual all-origin lower bound at the marked point yields an
entire-loop distance bound in the original chain metric. The upper
height on the loop uses just the two original endpoint decorations. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut RootForestGeometry CanonicalGraftAtlas StarPrefixCarrier
open DecorationPath PairedSideHeight CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient

theorem graftOriginPotential_incoming_le (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (z₀ : ℍ)
    (h₀ : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a z₀)))
    (v : GraftVertex g) (t : ℝ) :
    graftOriginPotential g ((canonicalGraftAtlas g).chart v • sidePoint 0 t) ≤
      Real.log (graftLambdas g v 0 / Real.sqrt 2) := by
  let L := graftLambdas g v
  let c := sideCentre L 0
  have hL := graftLambdas_positive g hP hC v
  have hLevels := cubicOriginHeight_side_levels L hL 0 t
  have hPos : 0 < L 0 / Real.sqrt 2 := div_pos (hL 0) (Real.sqrt_pos.mpr (by norm_num))
  have hA := graftOriginPotential_le_corner g hP hC z₀ h₀ v 0 (Or.inl (by decide)) (sidePoint 0 t)
  have hB := graftOriginPotential_le_corner g hP hC z₀ h₀ v 1 (Or.inl (by decide)) (sidePoint 0 t)
  change graftOriginPotential g _ ≤ Real.log
    (cubicOriginHeight L 0 / ((cubicOriginFrame 0)⁻¹ • sidePoint 0 t).im) at hA
  change graftOriginPotential g _ ≤ Real.log
    (cubicOriginHeight L (0+1) / ((cubicOriginFrame (0+1))⁻¹ • sidePoint 0 t).im) at hB
  rw [hLevels.1] at hA
  rw [hLevels.2] at hB
  rcases le_total t c with h | h
  · exact hA.trans (Real.log_le_log (mul_pos hPos (Real.exp_pos _))
      (mul_le_of_le_one_right hPos.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))))
  · exact hB.trans (Real.log_le_log (mul_pos hPos (Real.exp_pos _))
      (mul_le_of_le_one_right hPos.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))))

theorem graftIncoming_lambda_log (g : GraftedData) (p : BlackPort g.patch)
    (v : RealChildVertex (g.children p)) :
    Real.log (graftLambdas g (.inr ⟨p,v⟩) 0 / Real.sqrt 2) =
      Real.log (incomingLambda (patchCode g) (blackStub g p) / Real.sqrt 2) +
        incomingLabel (g.children p) v.val / 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw : 0 < incomingLambda (patchCode g) (blackStub g p) := Real.exp_pos _
  change Real.log ((incomingLambda (patchCode g) (blackStub g p) *
    vertexLambdas (g.children p) v.val 0) / Real.sqrt 2) = _
  rw [vertexLambdas_zero,show (incomingLambda (patchCode g) (blackStub g p) *
      incomingLambda (g.children p) v.val) / Real.sqrt 2 =
      (incomingLambda (patchCode g) (blackStub g p)/Real.sqrt 2) *
        incomingLambda (g.children p) v.val by ring]
  rw [show incomingLambda (g.children p) v.val =
    Real.exp (incomingLabel (g.children p) v.val / 2) from rfl,
    Real.log_mul (div_pos hw hs).ne' (Real.exp_pos _).ne',Real.log_exp]

/-- Exact whole-loop metric estimate from one lower bound on the actual
translated root decorations. -/
theorem graftOrigin_child_loop_barrier (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (G : GraftMetricRegularity g) (C : ℝ)
    (hLower : ∀ a : GraftOriginSite g,
      C ≤ graftOriginSiteLog g a ((canonicalGraftAtlas g).chart (.inl g.mark.1) • g.mark.2.2.val))
    (p : BlackPort g.patch) (v : RealChildVertex (g.children p)) (t : ℝ) :
    max 0 (C - Real.log (incomingLambda (patchCode g) (blackStub g p) / Real.sqrt 2) -
      incomingLabel (g.children p) v.val / 2) ≤
      dist (graftedAreaRoot g G) (graftPiece g G (.inr ⟨p,v⟩) (triangleSide 0 t)) := by
  let x₀ := (canonicalGraftAtlas g).chart (.inl g.mark.1) • g.mark.2.2.val
  let z := (canonicalGraftAtlas g).chart (.inr ⟨p,v⟩) • sidePoint 0 t
  let Γ := canonicalGraftGroup g
  let := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  have hB : BddBelow (range (fun a : GraftOriginSite g => graftOriginSiteLog g a x₀)) :=
    ⟨C,by rintro _ ⟨a,rfl⟩; exact hLower a⟩
  obtain ⟨f,hLip,hf⟩ := exists_graftOrbitOriginPotential g hP hC x₀ hB
  have hx : C ≤ graftOriginPotential g x₀ := by
    apply le_csInf
    · let a : GraftOriginSite g :=
        ⟨⟨(.inl g.mark.1,0),Or.inl (by change (0 : Fin 3) ≠ 2; decide)⟩,1⟩
      exact ⟨_,mem_range_self a⟩
    · rintro _ ⟨a,rfl⟩
      exact hLower a
  have hZ := graftOriginPotential_incoming_le g hP hC x₀ hB (.inr ⟨p,v⟩) t
  change graftOriginPotential g z ≤ _ at hZ
  rw [graftIncoming_lambda_log] at hZ
  have hDist := (hLip.comp (graftOrbitMap_lipschitz g G)).dist_le_mul
    (graftedAreaRoot g G) (graftPiece g G (.inr ⟨p,v⟩) (triangleSide 0 t))
  have hEq : graftOrbitMap g G (graftedAreaRoot g G) = projection Γ x₀ :=
    graftOrbitMap_piece g G (.inl g.mark.1) g.mark.2.2
  simp only [Function.comp_apply,one_mul,NNReal.coe_one,Real.dist_eq] at hDist
  rw [hEq,graftOrbitMap_piece] at hDist
  change |f (projection Γ x₀)-f (projection Γ z)| ≤ _ at hDist
  rw [hf,hf] at hDist
  have hh := (le_abs_self (graftOriginPotential g x₀ - graftOriginPotential g z)).trans hDist
  exact max_le dist_nonneg (by linarith only [hx,hZ,hh])

end WP.V5.Brownian.BC.GraftDeterministic
