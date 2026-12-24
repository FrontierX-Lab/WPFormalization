import Papers.WP.Proof.Spectral.Funnel.Energy.LocalizedGraphApproximation
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ClosedGraphTransport
import Papers.WP.Proof.Spectral.Funnel.Energy.RadialCutoffProfile

/-! The original graph and residual across a genuine physical marking,
with both complete cusp tails and the true support-area budget. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.IsometricTransplant
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups _root_.Topology

private theorem radial_multiplier_fixes_inner_cutoff
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (a : ℝ) (χ η : ℝ → ℝ) (hχ : ∀ r ≥ a, χ r = 0) (hη : ∀ r ≤ a, η r = 1)
    (u : ActualPDE.Surface Γ → ℂ) (x : ActualPDE.Surface Γ) :
    actualFunnelRadialCutoff Γ γ hγ η x • (actualFunnelRadialCutoff Γ γ hγ χ x • u x) =
      actualFunnelRadialCutoff Γ γ hγ χ x • u x := by
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (y : S) := OrbitSurface.projection Γ (E.symm y.val)
  by_cases hx : x ∈ range p
  · obtain ⟨y,rfl⟩ := hx
    have hR : 0 < (E (E.symm y.val)).1 := by rw [E.apply_symm_apply]; exact y.property.1
    have hOn (ψ : ℝ → ℝ) : actualFunnelRadialCutoff Γ γ hγ ψ (p y) = ψ y.val.1 := by
      have H := actualFunnelRadialCutoff_pullback Γ γ hγ ψ hinj (E.symm y.val) hR
      change actualFunnelRadialCutoff Γ γ hγ ψ (p y) = ψ (E (E.symm y.val)).1 at H
      rwa [E.apply_symm_apply] at H
    rw [hOn,hOn]
    by_cases h : y.val.1 ≤ a
    · simp only [hη _ h,one_smul]
    · simp only [hχ _ (lt_of_not_ge h).le,zero_smul,smul_zero]
  · have hOff (ψ : ℝ → ℝ) : actualFunnelRadialCutoff Γ γ hγ ψ x = 1 :=
      Function.extend_apply' (fun y : S => ψ y.val.1) (fun _ => 1) x hx
    simp only [hOff,one_smul]

private theorem exists_annular_graph_buffer (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ ζ : ℝ → ℝ, ∃ K : ℝ, ContDiff ℝ 1 ζ ∧ ζ (a/2) = 0 ∧ ζ (b+1) = 0 ∧
      (∀ r, |ζ r| ≤ 1) ∧ (∀ r, |deriv ζ r| ≤ K) ∧ ∀ r ∈ Icc a b, ζ r = 1 := by
  obtain ⟨C,_,hProf⟩ := exists_uniform_funnel_radial_cutoff
  obtain ⟨p,hp,hpB,hpN,hpF,hpD,_,_,_⟩ := hProf (a/2) (a/2) (half_pos ha)
  obtain ⟨q,hq,hqB,hqN,hqF,hqD,_,_,_⟩ := hProf b 1 zero_lt_one
  let ζ := q-p
  have ha' : a/2+a/2 = a := by ring
  refine ⟨ζ,C/1+C/(a/2),(hq.sub hp).of_le (by simp),?_,?_,?_,?_,?_⟩
  · change q (a/2)-p (a/2)=0
    rw [hpN _ le_rfl,hqN _ (by linarith),sub_self]
  · change q (b+1)-p (b+1)=0
    rw [hqF _ le_rfl,hpF _ (by linarith),sub_self]
  · intro r
    change |q r-p r| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hpB r).2,(hqB r).1], by linarith [(hpB r).1,(hqB r).2]⟩
  · intro r
    have hpd : DifferentiableAt ℝ p r := hp.differentiable (by simp) r
    have hqd : DifferentiableAt ℝ q r := hq.differentiable (by simp) r
    change |deriv (q-p) r| ≤ _
    rw [deriv_sub hqd hpd]
    exact (abs_sub _ _).trans (add_le_add (hqD r) (hpD r))
  · intro r hr
    change q r-p r=1
    rw [hqN _ hr.2,hpF _ (by rw [ha']; exact hr.1),sub_zero]

/-- The genuine noncompact cutoff graph pair is carried by the same
actual area-preserving local marking. A measurable target support has
exactly the area of the original cutoff's closed support. -/
theorem actual_funnel_radial_cutoff_graph_transplant
    (Γ Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (χ : ℝ → ℝ) (hχ : ∀ r ≥ a, χ r = 0)
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (hLocal : LocalMobiusInverse Γ Δ e)
    (hMP : MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val))
    (hBuffer : imageDomain Γ C ∪ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) 1)) ⊆ U)
    (u : ActualPDE.Surface Γ → ℂ)
    (hw : MemLp (fun x => actualFunnelRadialCutoff Γ γ hγ χ x • u x) 2 (OrbitSurface.area Γ))
    (d : ActualOperator.H Γ)
    (hPair : (hw.toLp (fun x => actualFunnelRadialCutoff Γ γ hγ χ x • u x), d) ∈
      ActualOperator.closedDifferentialGraph Γ) :
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    let f := transport e (fun x : U => w x.val)
    let v := transport e (fun x : U => d x.val)
    ∃ (hf : MemLp f 2 (OrbitSurface.area Δ)) (hv : MemLp v 2 (OrbitSurface.area Δ))
      (S : Set (ActualPDE.Surface Δ)), MeasurableSet S ∧ S ⊆ V ∧
      (∀ x ∉ S, f x = 0) ∧ OrbitSurface.area Δ S = OrbitSurface.area Γ (tsupport w) ∧
      (hf.toLp f, hv.toLp v) ∈ ActualOperator.closedDifferentialGraph Δ ∧
      ‖hf.toLp f‖ = ‖hw.toLp w‖ ∧
      ∀ β : ℝ, ‖hv.toLp v - β • hf.toLp f‖ = ‖d - β • hw.toLp w‖ := by
  dsimp only
  let μ := OrbitSurface.area Γ
  let ν := OrbitSurface.area Δ
  let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
  let f := transport e (fun x : U => w x.val)
  let v := transport e (fun x : U => d x.val)
  let A : Set U := Subtype.val ⁻¹' tsupport w
  let B : Set V := e '' A
  let S : Set (ActualPDE.Surface Δ) := Subtype.val '' B
  have hSupp : tsupport w ⊆ U := by
    apply (actual_funnel_cutoff_support_subset Γ C hc hInv γ hγ hCover hinj u a χ hχ).trans
    apply Subset.trans _ hBuffer
    apply union_subset_union (Subset.refl _)
    exact image_mono (image_mono (prod_mono (Icc_subset_Icc_right hab.le) (Subset.refl _)))
  have hA : MeasurableSet A := (isClosed_tsupport w).measurableSet.preimage measurable_subtype_coe
  have hB : MeasurableSet B := e.measurableEmbedding.measurableSet_image.mpr hA
  have hS : MeasurableSet S := (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image.mpr hB
  have hArea : ν S = μ (tsupport w) := by
    have he := hMP.measure_preimage hB.nullMeasurableSet
    rw [show e ⁻¹' B = A from preimage_image_eq _ e.injective,
      comap_subtype_coe_apply hU.measurableSet μ A, comap_subtype_coe_apply hV.measurableSet ν B] at he
    have h := show Subtype.val '' A = tsupport w from by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hSupp hx⟩,hx,rfl⟩
    rw [h] at he
    exact he.symm
  have hFZero (x : ActualPDE.Surface Δ) (hx : x ∉ S) : f x = 0 := by
    by_cases h : x ∈ V
    · let y : V := ⟨x,h⟩
      have hY : (e.symm y).val ∉ tsupport w := by
        intro hmem
        exact hx ⟨y,⟨e.symm y,hmem,e.apply_symm_apply y⟩,rfl⟩
      change transport e _ y.val = 0
      rw [transport_on]
      by_contra hNon
      exact hY (subset_tsupport w hNon)
    · exact transport_off e _ h
  obtain ⟨K,_,hProf⟩ := exists_uniform_funnel_radial_cutoff
  obtain ⟨η,hη,hηB,hηN,hηF,hηD,hηD₂,_,_⟩ := hProf a (b-a) (sub_pos.mpr hab)
  have hEtaB (r : ℝ) : |η r| ≤ 1 := by rw [abs_of_nonneg (hηB r).1]; exact (hηB r).2
  have hEtaF (r : ℝ) : r ≥ b → η r = 0 := by simpa only [add_sub_cancel] using hηF r
  obtain ⟨ζ,Kζ,hζ,hζa,hζb,hζB,hζD,hζone⟩ := exists_annular_graph_buffer a b ha hab.le
  have hFix (x : ActualPDE.Surface Γ) : actualFunnelRadialCutoff Γ γ hγ η x • w x = w x :=
    radial_multiplier_fixes_inner_cutoff Γ γ hγ hinj a χ η hχ hηN u x
  obtain ⟨p,q,hp,hq,hpc,hpS,hDiff,hpTer,hqTer⟩ :=
    actual_radial_supported_graph_approximation Γ hG C hc hconv hInv o ho γ hγ hAxis hSide hCover hinj
      (a/2) a b (b+1) (half_pos ha) (by linarith) hab.le (by linarith)
      η hη hEtaB hηN hEtaF (K/(b-a)) (K/(b-a)^2) hηD hηD₂
      ζ hζ hζa hζb Kζ (fun r _ => hζB r) (fun r _ => hζD r) hζone
      hBuffer w hw hFix d hPair
  have hd := Lp.memLp d
  have hD : Tendsto (fun n => (hq n).toLp (q n)) atTop (𝓝 (hd.toLp (fun x => d x))) := by
    rw [Lp.toLp_coeFn]
    exact hqTer
  obtain ⟨hf,hv,hGraph,hNorm,hRes⟩ := actual_graph_transport_of_supported_limit Γ Δ hU hV e hLocal hMP
    w (fun x => d x) hw hd p q hp hq hpc hpS hDiff hpTer hD
  refine ⟨hf,hv,S,hS,?_,hFZero,hArea,hGraph,hNorm,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro β
    simpa only [Lp.toLp_coeFn] using hRes β

end WP.V5.Spectral.FunnelModes
