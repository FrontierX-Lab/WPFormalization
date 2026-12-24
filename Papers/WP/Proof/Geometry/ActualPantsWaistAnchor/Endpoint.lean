import Papers.WP.Proof.Geometry.ActualPantsWaistAnchor.Compact

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsWaistAnchor
open Set Metric WP.V5.Task2.CriticalMoving WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial

lemma based_displacement_change_point (A:SL(2,ℝ)) (p q:ℍ) :
    dist p (A • p)≤2*dist p q+dist q (A • q) := by
  have ht:=dist_triangle p q (A • p)
  have hu:=dist_triangle q (A • q) (A • p)
  have he:dist (A • q) (A • p)=dist p q:=((isometry_smul ℍ A).dist_eq q p).trans (dist_comm q p)
  rw [he] at hu
  linarith

lemma actual_pair_conjugates_generate (w:ℝ) (δ:(sourceHom w).range) :
    Subgroup.closure ({(δ:SL(2,ℝ))⁻¹*generatingWord w 2*δ,
      (δ:SL(2,ℝ))⁻¹*generatingWord w 3*δ}:Set SL(2,ℝ))=(sourceHom w).range := by
  let φ:SL(2,ℝ)→*SL(2,ℝ):=(MulAut.conj ((δ:SL(2,ℝ))⁻¹)).toMonoidHom
  have hN : (sourceHom w).range.map φ=(sourceHom w).range :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((sourceHom w).range.le_normalizer ((sourceHom w).range.inv_mem δ.property))
  have him : ({(δ:SL(2,ℝ))⁻¹*generatingWord w 2*δ,
      (δ:SL(2,ℝ))⁻¹*generatingWord w 3*δ}:Set SL(2,ℝ))=
      φ '' ({generatingWord w 2,generatingWord w 3}:Set SL(2,ℝ)) := by
    rw [Set.image_pair]
    change _= {((δ:SL(2,ℝ))⁻¹*generatingWord w 2*((δ:SL(2,ℝ))⁻¹)⁻¹),
      ((δ:SL(2,ℝ))⁻¹*generatingWord w 3*((δ:SL(2,ℝ))⁻¹)⁻¹)}
    rw [inv_inv]
  rw [him,←MonoidHom.map_closure,actual_generating_pair_group,hN]

/-- At EVERY point of the original actual AB waist axis, a simultaneous
INNER conjugate of the two original primitive generators has ONE uniform
upper based-displacement budget. It still generates the COMPLETE same
group; no finite/positive-area shortcut or connector field is assumed. -/
theorem actual_waist_endpoint_generating_budget (d S:ℝ) (hd:0<d) :
    ∃C:ℝ,0<C ∧ ∀s∈Icc d S,∀hs:0<s,∀p∈range (waistAxis s hs),
      ∃δ:(sourceHom (2*Real.cosh (s/4))).range,
        Subgroup.closure ({(δ:SL(2,ℝ))⁻¹*generatingWord (2*Real.cosh (s/4)) 2*δ,
          (δ:SL(2,ℝ))⁻¹*generatingWord (2*Real.cosh (s/4)) 3*δ}:Set SL(2,ℝ))=
          (sourceHom (2*Real.cosh (s/4))).range ∧
        ∀n∈({2,3}:Set ℕ),
          dist p (((δ:SL(2,ℝ))⁻¹*generatingWord (2*Real.cosh (s/4)) n*δ) • p)≤C ∧
          translationLength ((δ:SL(2,ℝ))⁻¹*generatingWord (2*Real.cosh (s/4)) n*δ)≤C := by
  obtain ⟨A,hA,hAnchor⟩:=compact_waist_deck_normalization d S hd
  obtain ⟨B,hB,hWords⟩:=compact_generating_pair_budget d S
  refine ⟨2*A+B,by positivity,?_⟩
  intro s hs hspos p hp
  obtain ⟨m,hm⟩:=hAnchor s hs hspos p hp
  let δ:(sourceHom (2*Real.cosh (s/4))).range:=wordElement (2*Real.cosh (s/4)) 1 ^ m
  have hδ : (δ:SL(2,ℝ))=generatingWord (2*Real.cosh (s/4)) 1 ^ m:=rfl
  refine ⟨δ,actual_pair_conjugates_generate _ δ,?_⟩
  intro n hn
  have hq : dist ((δ:SL(2,ℝ)) • p) UpperHalfPlane.I≤A:=by
    rw [dist_comm,hδ]
    exact hm
  have hx:=based_displacement_change_point (generatingWord (2*Real.cosh (s/4)) n)
    ((δ:SL(2,ℝ)) • p) UpperHalfPlane.I
  have hbound : dist p (((δ:SL(2,ℝ))⁻¹*generatingWord (2*Real.cosh (s/4)) n*δ) • p)≤2*A+B := by
    have he : dist p (((δ:SL(2,ℝ))⁻¹*generatingWord (2*Real.cosh (s/4)) n*δ) • p)=
        dist ((δ:SL(2,ℝ)) • p) (generatingWord (2*Real.cosh (s/4)) n • ((δ:SL(2,ℝ)) • p)) := by
      rw [←(isometry_smul ℍ (δ:SL(2,ℝ))).dist_eq p]
      simp only [mul_smul,smul_inv_smul]
    rw [he]
    have hw:=(hWords s hs n hn).1
    linarith
  exact ⟨hbound,(Classification.translationLength_le_displacement _ p).trans hbound⟩

end WP.V5.Stage1.PantsWaistAnchor
