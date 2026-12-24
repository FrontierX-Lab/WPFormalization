import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginLevelDictionary.Scale

/-! The physical level is the actual relative incoming label/2 plus ONE
common scale constant. The physical origin scale is not fixed to one. -/
noncomputable section
namespace WP.V5.Brownian.BC.OriginLevelDictionary
open Common OriginCactusProposal
open WP.V5.Brownian.BC.Geometry

lemma actual_physical_signed_half (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] (v : Vertex (.inl t.val)) :
    finitePhysicalSignedLength t.val v/2=
      Real.log (finiteOriginScale t.val/Real.sqrt 2)+incomingLabel (.inl t.val) v/2 := by
  have hs : finiteOriginScale t.val≠0 := ne_of_gt (actual_finiteOriginScale_positive t)
  have h2 : Real.sqrt 2≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have he : finitePhysicalLambda t.val v/Real.sqrt 2=
      (finiteOriginScale t.val/Real.sqrt 2)*Real.exp (incomingLabel (.inl t.val) v/2) := by
    unfold finitePhysicalLambda incomingLambda
    ring
  rw [finitePhysicalSignedLength,he,Real.log_mul (div_ne_zero hs h2) (Real.exp_ne_zero _),Real.log_exp]
  ring

lemma actual_physical_edge_level (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) :
    finitePhysicalEdgeLevel t.val R v=
      finitePhysicalEdgeLevel t.val R (rootVertex (.inl t.val))+incomingLabel (.inl t.val) v/2 := by
  let _ := R.verticesFinite
  let _ := Fintype.ofFinite (Vertex (.inl t.val))
  change finitePhysicalSignedLength t.val v/2=
    finitePhysicalSignedLength t.val (rootVertex (.inl t.val))/2+incomingLabel (.inl t.val) v/2
  rw [actual_physical_signed_half,actual_physical_signed_half]
  simp [incomingLabel,rootVertex]

end WP.V5.Brownian.BC.OriginLevelDictionary
