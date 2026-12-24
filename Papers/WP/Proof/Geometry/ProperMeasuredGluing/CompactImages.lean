import Papers.WP.Proof.Geometry.ProperMeasuredGluing.CompactLimit
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGluing

/-- Compact pointwise convergence of eventual isometries suffices for the
actual images to enter any open neighbourhood of the limiting image. -/
theorem eventually_image_subset_of_isometries {X Y I : Type}
    [MetricSpace X] [MetricSpace Y] {L : Filter I}
    (K : Set X) (hK : IsCompact K) (F : I → X → Y) (f : X → Y)
    (hp : ∀ x ∈ K, Tendsto (fun n => F n x) L (𝓝 (f x)))
    (hi : ∀ᶠ n in L, Isometry (fun x : K => F n x.val))
    (V : Set Y) (hV : IsOpen V) (hv : f '' K ⊆ V) :
    ∀ᶠ n in L, F n '' K ⊆ V := by
  have hh (a : K) : ∃ d : ℝ, 0 < d ∧ ball (f a.val) d ⊆ V :=
    Metric.isOpen_iff.mp hV (f a.val) (hv ⟨a.val,a.property,rfl⟩)
  choose d hd hdV using hh
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun a : K => ball a.val (d a/3))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (div_pos (hd ⟨x,hx⟩) (by norm_num))⟩)
  have ha : ∀ᶠ n in L, ∀ a ∈ t, F n a.val ∈ ball (f a.val) (d a/3) := by
    apply (eventually_all_finite t.finite_toSet).mpr
    intro a _ha
    exact (hp a.val a.property).eventually (ball_mem_nhds _ (div_pos (hd a) (by norm_num)))
  filter_upwards [hi, ha] with n hni hna
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨a,hxa1⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hat,hxa⟩ := mem_iUnion.mp hxa1
  apply hdV a
  change dist (F n x) (f a.val) < d a
  have hm := hna a hat
  change dist (F n a.val) (f a.val) < d a/3 at hm
  change dist x a.val < d a/3 at hxa
  have heq := hni.dist_eq ⟨x,hx⟩ a
  change dist (F n x) (F n a.val) = dist x a.val at heq
  calc
    dist (F n x) (f a.val) ≤ dist (F n x) (F n a.val) + dist (F n a.val) (f a.val) := dist_triangle _ _ _
    _ = dist x a.val + dist (F n a.val) (f a.val) := by rw [heq]
    _ < d a := by linarith [hd a]

/-- Normal regular-measure comparison. No measure bound or pushforward law
is asserted as an interface field. -/
theorem measure_preimage_le_of_compact_images {X Y : Type}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (mu : Measure X) (nu : Measure Y)
    [Measure.InnerRegular mu] (f : X → Y) (hf : Continuous f)
    (hK : ∀ K : Set X, IsCompact K → mu K ≤ nu (f '' K))
    (A : Set Y) (hA : MeasurableSet A) : mu (f ⁻¹' A) ≤ nu A := by
  rw [(hA.preimage hf.measurable).measure_eq_iSup_isCompact mu]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hKC => ?_
  exact (hK K hKC).trans (measure_mono (image_subset_iff.mpr hKA))

end WP.V5.MeasuredGeometry.ProperGluing
