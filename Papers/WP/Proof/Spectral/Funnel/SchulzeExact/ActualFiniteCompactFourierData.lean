import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactLocalizer
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformPhysicalSquare
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualFourthPowerCoreTrace

/-! The finite physical cover of the actual retained source gives the
exact compact original Fourier trace inputs. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel

set_option maxHeartbeats 1500000 in
/-- On a compact local waist window on which the original finite
phase-square charts inject, the retained lifts and the joint compact
square assemble the actual continuous Fourier weights. -/
theorem exists_actual_finite_compact_fourier_data
    (T : Set ℝ≥0) (J : Finset ℍ) (K : Set ℍ) (hK : IsCompact K)
    (c : ℍ → ℂ) (δ : ℍ → ℝ) (η : ℍ → ℂ → ℝ)
    (hδ : ∀ i ∈ J, 0 < δ i)
    (hClosed : ∀ i ∈ J,
      affinePhysicalSquare (c i) (δ i) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ ActualPDE.upperHalfPlaneSet)
    (hη : ∀ i ∈ J, ContDiff ℝ ∞ (η i)) (hηc : ∀ i ∈ J, HasCompactSupport (η i))
    (hηI : ∀ i ∈ J, tsupport (η i) ⊆ affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hInj : ∀ i ∈ J, ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare (c i) (δ i)))
    (hPos : ∀ z ∈ K, ∃ i ∈ J, 0 < η i z)
    (θ : ∀ s : T, OrbitSurface (sourceGroup s) → ℝ) (hθ : ∀ s, Continuous (θ s))
    (hLift : ∀ s q, θ s q ≠ 0 → q ∈ OrbitSurface.projection (sourceGroup s) '' K)
    (hJoint : ∀ L : Set ℍ, IsCompact L →
      ContinuousOn (fun p : T × ℍ => (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
        (univ ×ˢ L)) :
    ∃ (a : ℍ → T → ℂ → ℝ) (G : ℍ → ∀ s : T, OrbitSurface (sourceGroup s) → ℂ),
      (∀ i ∈ J, ContinuousOn (Function.uncurry (a i)) (univ ×ˢ
        (affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1)))) ∧
      (∀ i ∈ J, ∀ s : T, Continuous (G i s) ∧ HasCompactSupport (G i s)) ∧
      (∀ i ∈ J, ∀ s : T, let q := OrbitSurface.projection (sourceGroup s) ∘ UpperHalfPlane.ofComplex
        ∀ x ∉ q '' physicalHalfOpenSquare (c i) (δ i), G i s x = 0) ∧
      (∀ i ∈ J, ∀ (s : T) z, z ∈ physicalHalfOpenSquare (c i) (δ i) →
        G i s (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex z)) =
          ((η i z ^ 4 * a i s z : ℝ) : ℂ)) ∧
      ∀ (s : T) x, (∑ i ∈ J, G i s x) = ((θ s x ^ 2 : ℝ) : ℂ) := by
  classical
  let O (i : ℍ) := affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1)
  let B (i : ℍ) := affinePhysicalSquare (c i) (δ i) '' (Icc 0 1 ×ˢ Icc 0 1)
  let A (i : ℍ) := UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare (c i) (δ i)
  let L := K ∪ ⋃ i ∈ J, UpperHalfPlane.ofComplex '' B i
  let e (i x : ℍ) := η i x
  let e₂ (i x : ℍ) := (e i x)^2
  have hOf : ContinuousOn UpperHalfPlane.ofComplex UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) hz).continuousAt.continuousWithinAt
  have hB (i : ℍ) : IsCompact (B i) := (isCompact_Icc.prod isCompact_Icc).image
    (by unfold affinePhysicalSquare; fun_prop)
  have hOB (i : ℍ) : O i ⊆ B i := image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hAB (i : ℍ) : physicalHalfOpenSquare (c i) (δ i) ⊆ B i :=
    image_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hOA (i : ℍ) : O i ⊆ physicalHalfOpenSquare (c i) (δ i) :=
    image_mono (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  have hL : IsCompact L := hK.union (J.isCompact_biUnion fun i hi =>
    (hB i).image_of_continuousOn (hOf.mono (hClosed i hi)))
  have hSub (i : ℍ) (hi : i ∈ J) (z : ℂ) (hz : z ∈ B i) : UpperHalfPlane.ofComplex z ∈ L :=
    Or.inr (mem_iUnion₂.mpr ⟨i,hi,mem_image_of_mem _ hz⟩)
  have he (i : ℍ) (hi : i ∈ J) : Continuous (e i) := (hη i hi).continuous.comp UpperHalfPlane.continuous_coe
  have heO (i : ℍ) (hi : i ∈ J) (x : ℍ) (h : e i x ≠ 0) : (x : ℂ) ∈ O i :=
    hηI i hi (subset_tsupport (η i) h)
  have heL (i : ℍ) (hi : i ∈ J) (x : ℍ) (h : e i x ≠ 0) : x ∈ L := by
    have h' := hSub i hi x (hOB i (heO i hi x h))
    simpa only [UpperHalfPlane.ofComplex_apply] using h'
  obtain ⟨ε,hε,G,hG,hOff,hRead,hPart⟩ := exists_actual_compact_fourth_power_localizers
    T J e K L hK hL subset_union_left he heL hPos A hInj
    (fun i hi x hx => hOA i (heO i hi x hx)) θ hθ hLift
  let a (_ : ℍ) (s : T) (z : ℂ) := (θ s (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex z)))^2 /
    max ε (literalCompactBumpMass J e₂ s (UpperHalfPlane.ofComplex z))
  refine ⟨a,G,?_,hG,?_,?_,hPart⟩
  · intro i hi
    obtain ⟨_,_,_,hMass,_,_⟩ := exists_literal_compact_bump_normalization J e₂ K L hK hL subset_union_left
      (fun i hi => (he i hi).pow 2) (fun i hi x hx => heL i hi x (fun h => hx (by simp [e₂,h])))
      (fun x hx => by obtain ⟨j,hj,h⟩ := hPos x hx; exact ⟨j,hj,sq_pos_of_pos h⟩)
    let D : Set (T × ℂ) := univ ×ˢ O i
    have hMap : ContinuousOn (fun p : T × ℂ => (p.1,UpperHalfPlane.ofComplex p.2)) D :=
      continuous_fst.continuousOn.prodMk ((hOf.mono ((hOB i).trans (hClosed i hi))).comp
        continuous_snd.continuousOn (fun _ hp => hp.2))
    have hML : MapsTo (fun p : T × ℂ => (p.1,UpperHalfPlane.ofComplex p.2)) D (univ ×ˢ L) :=
      fun p hp => ⟨mem_univ _,hSub i hi _ (hOB i hp.2)⟩
    have hMap' : ContinuousOn (fun p : T × ℂ => ((p.1 : ℝ≥0),UpperHalfPlane.ofComplex p.2)) D :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
        ((hOf.mono ((hOB i).trans (hClosed i hi))).comp continuous_snd.continuousOn (fun _ hp => hp.2))
    have hMaps' : MapsTo (fun p : T × ℂ => ((p.1 : ℝ≥0),UpperHalfPlane.ofComplex p.2)) D
        ((univ : Set ℝ≥0) ×ˢ L) :=
      fun p hp => ⟨mem_univ _,hSub i hi _ (hOB i hp.2)⟩
    let f : T × ℂ → ℝ≥0 × ℍ := fun p => ((p.1 : ℝ≥0),UpperHalfPlane.ofComplex p.2)
    let g : ℝ≥0 × ℍ → ℝ := fun p => literalCompactBumpMass J e₂ p.1 p.2
    have hM : ContinuousOn (g ∘ f) D :=
      ContinuousOn.comp (f := f) (g := g) (s := D) (t := (univ : Set ℝ≥0) ×ˢ L)
        hMass hMap' hMaps'
    have hN := (hJoint L hL).comp hMap hML
    have hD : ContinuousOn (fun p => max ε ((g ∘ f) p)) D :=
      (show ContinuousOn (fun _ => (ε : ℝ)) D from continuousOn_const).sup hM
    have hDen (p : T × ℂ) : max ε ((g ∘ f) p) ≠ 0 := (hε.trans_le (le_max_left _ _)).ne'
    exact hN.div hD (fun p _ => hDen p)
  · intro i hi s
    dsimp only
    intro x hx
    apply hOff i hi s x
    rintro ⟨z,hz,rfl⟩
    refine hx ⟨z,hz,?_⟩
    simp only [Function.comp_apply,UpperHalfPlane.ofComplex_apply]
  · intro i hi s z hz
    have hPos' : 0 < z.im := hClosed i hi (hAB i hz)
    have hzLift : ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = z :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hPos')
    have hx : UpperHalfPlane.ofComplex z ∈ A i := by
      change ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) ∈ physicalHalfOpenSquare (c i) (δ i)
      rwa [hzLift]
    have h := hRead i hi s (UpperHalfPlane.ofComplex z) hx
    have heq : e i (UpperHalfPlane.ofComplex z) = η i z := by
      change η i ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = η i z
      rw [hzLift]
    simpa only [a,heq,e₂] using h

end WP.V5.Spectral.SchulzeExact
