import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartGraphMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

/-! A prescribed old transverse germ can meet the target parallel with
unchanged angular parameter on a full neighborhood of its meridian. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Function Metric Set Topology
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Produce the literal target graph near the seam, while every vertical
track of the change stays in the chosen physical chart neighborhood. -/
theorem exists_local_meridian_graph_flattening_with_exact_flat_interval (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (s₀ r : ℝ) (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (hSegment : ∀ t ∈ Icc (0 : ℝ) 1, (s₀,f s₀+t*(r-f s₀))∈W) :
    ∃ (a c d b : ℝ) (ψ : ℝ → ℝ), a < c ∧ c < s₀ ∧ s₀ < d ∧ d < b ∧
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc (0 : ℝ) 1 ∧ support ψ = Ioo a b ∧
      (∀ x, ψ x = 1 ↔ x ∈ Icc c d) ∧
      graphSlideTrack a b f (fun x => f x+ψ x*(r-f x)) ⊆ W := by
  let P (z : ℝ×ℝ) := (z.1,f z.1+z.2*(r-f z.1))
  have hP : Continuous P := continuous_fst.prodMk
    ((hf.continuous.comp continuous_fst).add (continuous_snd.mul
      (continuous_const.sub (hf.continuous.comp continuous_fst))))
  have hSingleton : ({s₀} : Set ℝ) ×ˢ Icc 0 1 ⊆ P ⁻¹' W := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x=s₀ at hx
    subst x
    exact hSegment t ht
  obtain ⟨V,T,hV,_,hS₀,hTO,hVT⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc (hW.preimage hP) hSingleton
  have hs₀ : s₀∈V := hS₀ rfl
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hs₀)
  let a := s₀-ε/2
  let b := s₀+ε/2
  let J := Icc (s₀-ε/4) (s₀+ε/4)
  have hJ : J ⊆ Ioo a b := by
    rintro s ⟨hs,hs'⟩
    change s₀-ε/2<s ∧ s<s₀+ε/2
    exact ⟨by linarith,by linarith⟩
  have hInside : Icc a b ⊆ V := by
    intro s h
    apply hεV
    rw [mem_ball,Real.dist_eq,abs_lt]
    have hlo : s₀ - ε / 2 ≤ s := h.1
    have hhi : s ≤ s₀ + ε / 2 := h.2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨ψ,hψ,hψRange,hψSupport,hψOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Ioo isClosed_Icc hJ
  let c := s₀-ε/4
  let d := s₀+ε/4
  let g (x : ℝ) := f x+ψ x*(r-f x)
  refine ⟨a,c,d,b,ψ,by dsimp [a,c]; linarith,by dsimp [c]; linarith,by dsimp [d]; linarith,
    by dsimp [d,b]; linarith,hψ,hψRange,hψSupport,fun x => (hψOne x).symm,?_⟩
  rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
  have hψx := hψRange (mem_range_self x)
  have htψ : t*ψ x∈Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hψx.1,
    (mul_le_mul_of_nonneg_right ht.2 hψx.1).trans (by simpa only [one_mul] using hψx.2)⟩
  have hTrack : P (x,t*ψ x)∈W := hVT (show (x,t*ψ x)∈V ×ˢ T from
    ⟨hInside hx,hTO htψ⟩)
  convert hTrack using 1
  apply Prod.ext
  · rfl
  · dsimp [g,P]
    ring

/-- Flatten an original smooth graph near the prescribed seam. -/
theorem exists_local_meridian_graph_flattening (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (s₀ r : ℝ) (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (hSegment : ∀ t ∈ Icc (0 : ℝ) 1, (s₀,f s₀+t*(r-f s₀))∈W) :
    ∃ (a b : ℝ) (g : ℝ → ℝ), s₀∈Ioo a b ∧ ContDiff ℝ ∞ g ∧
      EqOn f g (Ioo a b)ᶜ ∧ g =ᶠ[𝓝 s₀] (fun _ => r) ∧
      graphSlideTrack a b f g ⊆ W := by
  obtain ⟨a,c,d,b,ψ,ha,hc,hd,hb,hψ,hRange,hSupport,hLevel,hTrack⟩ :=
    exists_local_meridian_graph_flattening_with_exact_flat_interval f hf s₀ r W hW hSegment
  let g (x : ℝ) := f x+ψ x*(r-f x)
  have hg : ContDiff ℝ ∞ g := hf.add (hψ.mul (contDiff_const.sub hf))
  refine ⟨a,b,g,⟨ha.trans hc,hd.trans hb⟩,hg,?_,?_,hTrack⟩
  · intro x hx
    have h0 : ψ x=0 := notMem_support.mp (hSupport.symm ▸ hx)
    simp [g,h0]
  · filter_upwards [isOpen_Ioo.mem_nhds ⟨hc,hd⟩] with x hx
    have he := (hLevel x).mpr (Ioo_subset_Icc_self hx)
    simp [g,he]


end WP.Spectral.RelativeGeodesic
