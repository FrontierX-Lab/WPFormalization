import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.JordanCrossingParity
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.CrossingTransport
import Papers.WP.Proof.Topology.StandardOrientableModel
import Mathlib.Geometry.Manifold.Instances.Sphere
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.PlanarCapping
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.Specification

noncomputable section SphereJordanCrossingParity

/-! Actual sphere case of simple-loop intersection parity. The removed
point is chosen off both traces inside the supplied crossing chart. -/

set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive
open WP.V5.Local.ConformalWitness.ActualCrossing
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

private theorem off_crossing_traces {X : Type} [TopologicalSpace X]
    {C D : Set X} {p : X} (h : CrossAt C D p) : ∃ q : X, q ∉ C ∧ q ∉ D := by
  obtain ⟨e, hp, he, hAxes⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target ((0 : ℝ), (0 : ℝ))
    (by simpa only [he] using e.map_source hp)
  let w : ℝ × ℝ := (r/2, r/2)
  have hw : w ∈ e.target := by
    apply hball
    rw [← ball_prod_same (0 : ℝ) (0 : ℝ), Real.ball_zero_eq_Ioo]
    exact ⟨⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩,
      ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩⟩
  have hx := hAxes _ (e.symm.map_source hw)
  rw [e.right_inv hw] at hx
  refine ⟨e.symm w, fun hc => ?_, fun hd => ?_⟩
  · have hz := hx.1.mp hc
    dsimp [w] at hz
    linarith
  · have hz := hx.2.mp hd
    dsimp [w] at hz
    linarith

private def loopInOpen {X : Type} [TopologicalSpace X] (U : Set X)
    (f : ClosedLoop X) (hf : f.trace ⊆ U) : ClosedLoop U where
  map := ⟨fun t => ⟨f.map t, hf (mem_range_self t)⟩,
    f.map.continuous.subtype_mk _⟩
  closed := Subtype.ext f.closed

private theorem trace_loopInOpen {X : Type} [TopologicalSpace X] (U : Set X)
    (f : ClosedLoop X) (hf : f.trace ⊆ U) :
    (loopInOpen U f hf).trace = Subtype.val ⁻¹' f.trace := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩

/-- A single crossing is impossible within an actual open plane chart
that contains both of the original traces. -/
theorem simple_loops_not_single_crossing_in_plane_embedding {X : Type} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U) (E : U → ℂ) (hE : IsOpenEmbedding E)
    (f g : ClosedLoop X) (hf : f.Simple) (hg : g.Simple)
    (hFU : f.trace ⊆ U) (hGU : g.trace ⊆ U) : ¬ SingleCrossing f g := by
  rintro ⟨p, hIntersect, hCross⟩
  have hp : p ∈ f.trace ∩ g.trace := hIntersect.symm ▸ mem_singleton p
  let q : U := ⟨p, hFU hp.1⟩
  let fU := loopInOpen U f hFU
  let gU := loopInOpen U g hGU
  let E' : C(U, ℂ) := ⟨E, hE.continuous⟩
  let fP := mapLoop E' fU
  let gP := mapLoop E' gU
  let i : U → X := Subtype.val
  have hi : IsOpenEmbedding i := hU.isOpenEmbedding_subtypeVal
  have hfP : fP.Simple := by
    intro s hs t ht he
    exact hf hs ht (congrArg Subtype.val (hE.injective he))
  have hgP : gP.Simple := by
    intro s hs t ht he
    exact hg hs ht (congrArg Subtype.val (hE.injective he))
  have hF : fP.trace = E '' (i ⁻¹' f.trace) := by
    rw [← trace_loopInOpen U f hFU]
    exact range_comp E fU.map
  have hG : gP.trace = E '' (i ⁻¹' g.trace) := by
    rw [← trace_loopInOpen U g hGU]
    exact range_comp E gU.map
  have hpull : i ⁻¹' ({p} : Set X) = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      apply Subtype.ext
      exact hx
    · intro hx
      exact congrArg Subtype.val hx
  have heq : fP.trace ∩ gP.trace = {E q} := by
    rw [hF, hG, ← image_inter hE.injective, ← preimage_inter, hIntersect, hpull, image_singleton]
  have ht := crossAt_preimage_openEmbedding i hi f.trace g.trace q hCross
  have ht' := crossAt_openEmbedding E hE _ _ q ht
  apply planar_simple_loops_not_single_crossing fP gP hfP hgP
  exact ⟨E q, heq, by rwa [hF, hG]⟩

/-- A single crossing is impossible within an actual open plane chart
that contains both of the original traces. -/
theorem simple_loops_not_single_crossing_in_planar_open {X : Type} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U) (E : U ≃ₜ ℂ)
    (f g : ClosedLoop X) (hf : f.Simple) (hg : g.Simple)
    (hFU : f.trace ⊆ U) (hGU : g.trace ⊆ U) : ¬ SingleCrossing f g :=
  simple_loops_not_single_crossing_in_plane_embedding U hU E E.isOpenEmbedding f g hf hg hFU hGU

#print axioms simple_loops_not_single_crossing_in_plane_embedding

private def spherePlane (q : SphereRepresentative) : ({q}ᶜ : Set SphereRepresentative) ≃ₜ ℂ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let e := stereographic' 2 q
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  exact ((Homeomorph.setCongr (stereographic'_source q).symm).trans e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target q)).trans
      ((Homeomorph.Set.univ _).trans (E.toHomeomorph.trans Complex.equivRealProdCLM.symm.toHomeomorph)))

/-- The closed genus-zero representative satisfies actual crossing
parity, including the point at infinity of any fixed planar chart. -/
theorem sphere_simple_loops_not_single_crossing
    (f g : ClosedLoop SphereRepresentative) (hf : f.Simple) (hg : g.Simple) :
    ¬ SingleCrossing f g := by
  intro h
  have h' := h
  obtain ⟨p, _, hCross⟩ := h'
  obtain ⟨q, hqF, hqG⟩ := off_crossing_traces hCross
  exact simple_loops_not_single_crossing_in_planar_open {q}ᶜ isOpen_compl_singleton
    (spherePlane q) f g hf hg
    (fun _ hx hq => hqF ((mem_singleton_iff.mp hq) ▸ hx))
    (fun _ hx hq => hqG ((mem_singleton_iff.mp hq) ▸ hx)) h

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end SphereJordanCrossingParity

noncomputable section ActualGenusZeroParity

/-! Exact full genus-zero parity, using the actual sphere at boundary count
zero and the original free-side capping for every positive boundary count. -/

set_option autoImplicit false

open Set _root_.Topology
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.StandardOrientable
open WP.Topology.SimpleLoopPrimitive
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ActualCrossing
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

namespace WP.V5.Local.ConformalWitness.ModelDictionaryCandidate

private def closedLoopOnOpen {X : Type} [TopologicalSpace X] {U : Set X}
    (f : ClosedLoop X) (hF : ∀ t, f.map t ∈ U) : ClosedLoop U where
  map := ⟨fun t => ⟨f.map t, hF t⟩, f.map.continuous.subtype_mk _⟩
  closed := Subtype.ext f.closed

private theorem closedLoopOnOpen_trace {X : Type} [TopologicalSpace X] {U : Set X}
    (f : ClosedLoop X) (hF : ∀ t, f.map t ∈ U) :
    (closedLoopOnOpen f hF).trace = Subtype.val ⁻¹' f.trace := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, h⟩
    exact ⟨t, Subtype.ext h⟩

private theorem no_single_crossing_into_sphere {X : Type} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U) (F : C(U, SphereRepresentative))
    (hF : IsOpenEmbedding F) (f g : ClosedLoop X) (hf : f.Simple) (hg : g.Simple)
    (hfU : ∀ t, f.map t ∈ U) (hgU : ∀ t, g.map t ∈ U) : ¬ SingleCrossing f g := by
  rintro ⟨p, hint, hp⟩
  have hpF : p ∈ f.trace := (hint.symm ▸ mem_singleton p : p ∈ f.trace ∩ g.trace).1
  have hpU : p ∈ U := by
    obtain ⟨t, rfl⟩ := hpF
    exact hfU t
  let q := (⟨p, hpU⟩ : U)
  let fU := closedLoopOnOpen f hfU
  let gU := closedLoopOnOpen g hgU
  have hfs : (mapLoop F fU).Simple := by
    intro s hs t ht he
    exact hf hs ht (congrArg Subtype.val (hF.injective he))
  have hgs : (mapLoop F gU).Simple := by
    intro s hs t ht he
    exact hg hs ht (congrArg Subtype.val (hF.injective he))
  have hh : fU.trace ∩ gU.trace = {q} := by
    rw [closedLoopOnOpen_trace, closedLoopOnOpen_trace, ← preimage_inter, hint]
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      apply Subtype.ext
      exact hx
    · intro hx
      exact congrArg Subtype.val hx
  have hCross : CrossAt fU.trace gU.trace q := by
    rw [closedLoopOnOpen_trace, closedLoopOnOpen_trace]
    exact crossAt_preimage_openEmbedding _ hU.isOpenEmbedding_subtypeVal f.trace g.trace q hp
  obtain ⟨hi, hc⟩ := singleCrossing_image F hF fU.trace gU.trace q hh hCross
  exact sphere_simple_loops_not_single_crossing _ _ hfs hgs ⟨F q,
    by simpa only [ClosedLoop.trace, mapLoop, ContinuousMap.coe_comp, ← range_comp] using hi,
    by simpa only [ClosedLoop.trace, mapLoop, ContinuousMap.coe_comp, ← range_comp] using hc⟩

/-- No two actual simple interior traces of the literal planar model have
one transverse crossing, at any boundary count. -/
theorem original_genus_zero_parity : GenusZeroParityTarget := by
  intro b f g hf hg hfBoundary hgBoundary
  cases b with
  | zero =>
    exact sphere_simple_loops_not_single_crossing f g hf hg
  | succ b =>
    let hb : 0 < b + 1 := Nat.succ_pos _
    let U := (freeSideSet 0 (b + 1))ᶜ
    let F : C(U, SphereRepresentative) :=
      ⟨fun z => planarCapping (b + 1) hb z.val,
        (continuous_planarCapping (b + 1) hb).comp continuous_subtype_val⟩
    exact no_single_crossing_into_sphere U (isOpen_planarInterior (b + 1) hb) F
      (isOpenEmbedding_planarCapping (b + 1) hb) f g hf hg hfBoundary hgBoundary

end WP.V5.Local.ConformalWitness.ModelDictionaryCandidate

end ActualGenusZeroParity
