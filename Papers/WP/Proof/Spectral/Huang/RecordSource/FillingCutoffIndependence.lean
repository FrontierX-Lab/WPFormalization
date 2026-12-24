import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP.External WP.External.HyperbolicPacking WP.External.ShortFullFillingGeometry Finset

/-- The actual intrinsic filling sum is independent of an enlarged cutoff.
Every extra primitive and every extra repetition vanishes by the test support;
no abstract recording equivalence or orbital identity is assumed. -/
theorem filling_orbital_cutoff_mono {h a k:ℕ}{x:Fin k→ℝ}
    (S:HuangBorderedSurface.{u,w} h a k x)(f:ℝ→ℝ){T U:ℝ}
    (hTU:T≤U)(hf:∀z,T < |z| → f z=0) :
    huangFillingOrbital S f T=huangFillingOrbital S f U := by
  classical
  have hpos (γ:S.model.curves.Primitive) : 0<S.model.curves.length γ :=
    (S.model.curves.representative γ).period_pos
  have hcat : (S.model.curves.short T).filter (FullFilling S.model S.boundary)⊆
      (S.model.curves.short U).filter (FullFilling S.model S.boundary) := by
    intro γ hγ
    obtain ⟨hs,hfill⟩ := mem_filter.mp hγ
    exact mem_filter.mpr ⟨(S.model.curves.mem_short U γ).mpr
      (((S.model.curves.mem_short T γ).mp hs).trans hTU),hfill⟩
  unfold huangFillingOrbital
  calc
    _ = ∑γ∈(S.model.curves.short T).filter (FullFilling S.model S.boundary),
        ∑ν∈Icc 1 ⌊U/S.model.curves.length γ⌋₊,
          S.model.curves.length γ*f ((ν:ℝ)*S.model.curves.length γ)/
            Real.sinh ((ν:ℝ)*S.model.curves.length γ/2) := by
      apply sum_congr rfl
      intro γ _hγ
      apply sum_subset
      · intro ν hν
        obtain ⟨hν1,hνT⟩ := mem_Icc.mp hν
        exact mem_Icc.mpr ⟨hν1,hνT.trans (Nat.floor_mono
          ((div_le_div_iff_of_pos_right (hpos γ)).mpr hTU))⟩
      · intro ν hν hnν
        have hνT : ⌊T/S.model.curves.length γ⌋₊<ν := by
          simp only [mem_Icc] at hν hnν
          omega
        rw [huang_repetition_vanish f T hf (hpos γ) hνT]
        simp only [mul_zero,zero_div]
    _ = _ := by
      apply sum_subset hcat
      intro γ hγ hnγ
      have hfill := (mem_filter.mp hγ).2
      have hlen : T<S.model.curves.length γ := by
        apply lt_of_not_ge
        intro hle
        apply hnγ
        exact mem_filter.mpr ⟨(S.model.curves.mem_short T γ).mpr hle,hfill⟩
      apply sum_eq_zero
      intro ν hν
      have hν1 : (1:ℝ)≤ν := by exact_mod_cast (mem_Icc.mp hν).1
      have hcut : T<(ν:ℝ)*S.model.curves.length γ := hlen.trans_le
        (le_mul_of_one_le_left (hpos γ).le hν1)
      rw [hf _ (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg ν) (hpos γ).le)];exact hcut)]
      simp only [mul_zero,zero_div]

/-- Same actual bordered model at every intrinsic WP point, before integrating
or normalizing. The positive-boundary FN identification is unnecessary for
this pointwise cutoff identity. -/
theorem carrier_fibre_cutoff_mono {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (B:HuangBorderedModuliFamily.{u,v,w} G)(h a k:ℕ)(hs:WP.Stable h (a+k))
    (x:Fin k→ℝ)(f:ℝ→ℝ){T U:ℝ}(hTU:T≤U)(hf:∀z,T < |z| → f z=0) :
    huangCarrierFibre G B h a k hs x f T=huangCarrierFibre G B h a k hs x f U := by
  classical
  by_cases hx : ∀i,0<x i
  · have eT : huangCarrierFibre G B h a k hs x f T=
        (∫X,huangFillingOrbital (B.realize h a k hs x hx X) f T
          ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a x))/wpVolume G h (a+k) (carrierBoundaryLengths a x) := dite_eq_left hx
    have eU : huangCarrierFibre G B h a k hs x f U=
        (∫X,huangFillingOrbital (B.realize h a k hs x hx X) f U
          ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a x))/wpVolume G h (a+k) (carrierBoundaryLengths a x) := dite_eq_left hx
    refine eT.trans ((congrArg (fun z:ℝ=>z/wpVolume G h (a+k) (carrierBoundaryLengths a x)) ?_).trans eU.symm)
    apply MeasureTheory.integral_congr_ae
    exact MeasureTheory.ae_of_all _ (fun X=>filling_orbital_cutoff_mono (B.realize h a k hs x hx X) f hTU hf)
  · exact (dite_eq_right hx : huangCarrierFibre G B h a k hs x f T=0).trans
      (dite_eq_right hx : huangCarrierFibre G B h a k hs x f U=0).symm
end WP.V5.Spectral.RecordsProof
