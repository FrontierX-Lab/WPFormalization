import Papers.WP.Proof.Geometry.ActualNativeTubeOpenCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped Topology
open Set _root_.Topology

namespace WP.Topology.ActualClosedCoverHomotopy
variable {D : Type u} [TopologicalSpace D]

/-- The actual endpoint map, restricted to a proved subset, with its genuine continuity. -/
def endpointToSubset (T : Set D) (H : C(unitInterval × D, D))
    (h1 : ∀ x, H (1, x) ∈ T) : C(D, T) :=
  ⟨fun x => ⟨H (1, x), h1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- A proved strong deformation gives the whole genuine homotopy equivalence
to its actual subset. -/
def strongRetractionEquiv (T : Set D) (H : C(unitInterval × D, D))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ T)
    (hfix : ∀ s x, x ∈ T → H (s, x) = x) : ContinuousMap.HomotopyEquiv D T where
  toFun := endpointToSubset T H h1
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := by
    let q : C(D, D) := ⟨fun x => H (1, x),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let Hq : (ContinuousMap.id D).Homotopy q := {
      toContinuousMap := H
      map_zero_left := h0
      map_one_left _ := rfl }
    exact ⟨Hq.symm⟩
  right_inv := by
    have he : (endpointToSubset T H h1).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(T, D)) = ContinuousMap.id T := by
      ext x
      exact hfix 1 x.val x.property
    rw [he]

/-- Closed-copy pasting of a real neighborhood contraction.
No signed-side preservation is needed. -/
theorem exists_closed_side_contraction (T₀ T₁ : Set D)
    (hc₀ : IsClosed T₀) (hc₁ : IsClosed T₁) (hcover : T₀ ∪ T₁ = univ)
    {Y : Type v} [TopologicalSpace Y] (κ : Y → D) (hκ : IsOpenEmbedding κ)
    (hseam : T₀ ∩ T₁ ⊆ range κ) (H : C(unitInterval × Y, Y))
    (h0 : ∀ y, H (0, y) = y) (h1 : ∀ y, κ (H (1, y)) ∈ T₀ ∩ T₁)
    (hfix : ∀ s y, κ y ∈ T₀ ∩ T₁ → H (s, y) = y) :
    ∃ F : C(unitInterval × ↥(T₀ ∪ range κ), ↥(T₀ ∪ range κ)),
      (∀ x, F (0, x) = x) ∧ (∀ x, (F (1, x)).val ∈ T₀) ∧
      (∀ s x, x.val ∈ T₀ → F (s, x) = x) := by
  classical
  let U := T₀ ∪ range κ
  let e := hκ.isEmbedding.toHomeomorph
  have heval (x : range κ) : κ (e.symm x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hUK (x : U) (hx : x.val ∈ T₁) : x.val ∈ range κ := by
    rcases x.property with h | h
    · exact hseam ⟨h, hx⟩
    · exact h
  let C₀ : Set (unitInterval × U) := {p | p.2.val ∈ T₀}
  let C₁ : Set (unitInterval × U) := {p | p.2.val ∈ T₁}
  let f : unitInterval × U → D := fun p =>
    if hp : p.2.val ∈ T₀ then p.2.val else
      κ (H (p.1, e.symm ⟨p.2.val, p.2.property.resolve_left hp⟩))
  let f₀ : C₀ → D := fun p => p.val.2.val
  let f₁ : C₁ → D := fun p =>
    κ (H (p.val.1, e.symm ⟨p.val.2.val, hUK p.val.2 p.property⟩))
  have hκc : Continuous κ := hκ.continuous
  have hf₀ : Continuous f₀ := by fun_prop
  have hf₁ : Continuous f₁ := by fun_prop
  have heq₀ (p : C₀) : f p.val = f₀ p := by
    exact dite_eq_left p.property
  have heq₁ (p : C₁) : f p.val = f₁ p := by
    by_cases hp : p.val.2.val ∈ T₀
    · have hxy : κ (e.symm ⟨p.val.2.val, hUK p.val.2 p.property⟩) ∈ T₀ ∩ T₁ := by
        rw [heval]
        exact ⟨hp, p.property⟩
      simp only [f, f₁, dite_eq_left hp, hfix _ _ hxy, heval]
    · simp only [f, f₁, dite_eq_right hp]
  have hC₀ : IsClosed C₀ := hc₀.preimage (continuous_subtype_val.comp continuous_snd)
  have hC₁ : IsClosed C₁ := hc₁.preimage (continuous_subtype_val.comp continuous_snd)
  have hCcover : C₀ ∪ C₁ = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    change p.2.val ∈ T₀ ∨ p.2.val ∈ T₁
    rw [← mem_union, hcover]
    trivial
  have hfOn₀ : ContinuousOn f C₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf₀.congr (fun p => (heq₀ p).symm)
  have hfOn₁ : ContinuousOn f C₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf₁.congr (fun p => (heq₁ p).symm)
  have hfc : Continuous f := by
    rw [← continuousOn_univ, ← hCcover]
    exact hfOn₀.union_of_isClosed hfOn₁ hC₀ hC₁
  have hfU (p : unitInterval × U) : f p ∈ U := by
    by_cases hp : p.2.val ∈ T₀
    · exact Or.inl (by simpa only [f, dite_eq_left hp] using hp)
    · exact Or.inr (by simpa only [f, dite_eq_right hp] using
        (show κ (H (p.1, e.symm ⟨p.2.val, p.2.property.resolve_left hp⟩)) ∈ range κ from ⟨_, rfl⟩))
  let F : C(unitInterval × U, U) := ⟨fun p => ⟨f p, hfU p⟩, hfc.subtype_mk _⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    by_cases hx : x.val ∈ T₀
    · change f (0, x) = x.val
      exact dite_eq_left hx
    · change f (0, x) = x.val
      simp only [f, dite_eq_right hx]
      rw [h0, heval]
  · intro x
    by_cases hx : x.val ∈ T₀
    · change f (1, x) ∈ T₀
      simpa only [f, dite_eq_left hx] using hx
    · change f (1, x) ∈ T₀
      simp only [f, dite_eq_right hx]
      exact (h1 _).1
  · intro s x hx
    apply Subtype.ext
    change f (s, x) = x.val
    exact dite_eq_left hx

/-- The actual embedded original carrier, with both ENTIRE inverse/section triangles. -/
theorem exists_original_carrier_equiv {X : Type v} [TopologicalSpace X]
    (j : X → D) (hj : IsEmbedding j) (H : C(unitInterval × D, D))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ range j)
    (hfix : ∀ s x, x ∈ range j → H (s, x) = x) :
    ∃ e : ContinuousMap.HomotopyEquiv D X,
      (∀ x, e (j x) = x) ∧ (∀ x, e.symm x = j x) ∧
      (∀ x, j (e x) = H (1, x)) := by
  let E := strongRetractionEquiv (range j) H h0 h1 hfix
  let e := E.trans hj.toHomeomorph.symm.toHomotopyEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x
    apply hj.injective
    calc
      j (e (j x)) = H (1, j x) :=
        congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
      _ = j x := hfix 1 (j x) (mem_range_self x)
  · intro x
    rfl
  · intro x
    exact congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)

end WP.Topology.ActualClosedCoverHomotopy

open scoped UpperHalfPlane MatrixGroups
open Metric
namespace WP.Geometry.HyperbolicModel.FiniteCut
open ConvexDomain PrimitiveAxisBridge Axial.CyclicCoordinates
open WP.External.HyperbolicPacking WP.Topology.ActualClosedCoverHomotopy
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "J" => ConnectedComponents B
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "a" => finiteCutEvenBoundaryAxis Δ F hs hd z hz

/-- Genuine SAME-double open-cover homotopies, with whole original Q/B inverse/section diagrams. -/
theorem exists_actual_finiteCut_native_cover_homotopies (hB : (B).Nonempty) :
    letI : Nonempty B := hB.to_subtype
    let D := finiteCutMetricDouble Δ F z hB
    let L := finiteCutDoubleLeft Δ F z hB
    let R := finiteCutDoubleRight Δ F z hB
    ∃ K : Set D, IsOpen K ∧ L '' B ⊆ K ∧
      IsOpen (range L ∪ K) ∧ IsOpen (range R ∪ K) ∧
      (range L ∪ K) ∪ (range R ∪ K) = univ ∧
      (range L ∪ K) ∩ (range R ∪ K) = K ∧
      ∃ HU : C(unitInterval × ↥(range L ∪ K), ↥(range L ∪ K)),
      ∃ HV : C(unitInterval × ↥(range R ∪ K), ↥(range R ∪ K)),
      ∃ eU : ContinuousMap.HomotopyEquiv ↥(range L ∪ K) (Q).Point,
      ∃ eV : ContinuousMap.HomotopyEquiv ↥(range R ∪ K) (Q).Point,
      ∃ eK : ContinuousMap.HomotopyEquiv K B,
        (∀ p, HU (0, p) = p) ∧ (∀ p, HV (0, p) = p) ∧
        (∀ s p, p.val ∈ range L → HU (s, p) = p) ∧
        (∀ s p, p.val ∈ range R → HV (s, p) = p) ∧
        (∀ p, eU p = WP.Geometry.MetricDouble.fold B (HU (1, p)).val) ∧
        (∀ p, eV p = WP.Geometry.MetricDouble.fold B (HV (1, p)).val) ∧
        (∀ x, eU ⟨L x, Or.inl (mem_range_self x)⟩ = x ∧ (eU.symm x).val = L x) ∧
        (∀ x, eV ⟨R x, Or.inl (mem_range_self x)⟩ = x ∧ (eV.symm x).val = R x) ∧
        (∀ b, (eK.symm b).val = L b.val) ∧
        (∀ b (p : K), p.val = L b.val → eK p = b) := by
  classical
  let : Nonempty B := hB.to_subtype
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨γ, hγ, κ, _σ, hκ, hw, hzero, _hsign, hUo, hVo, hcover, hinter, _e, _he⟩ :=
    exists_actual_finiteCut_signed_native_cover Δ hf F hs hd z hz hB
  let (k : J) : DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
    cyclic_discreteTopology (γ k) (hγ k)
  let (k : J) : IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul (γ k) (hγ k)
  let W := fun k => Real.arsinh (1 / Real.sinh ((a k).period / 2))
  let Y := Σ k, cyclicTube (γ k) (hγ k) (W k)
  let K := range κ
  let L := finiteCutDoubleLeft Δ F z hB
  let R := finiteCutDoubleRight Δ F z hB
  let H : C(unitInterval × Y, Y) := NativeFamily.contraction
    (fun k => (γ k : SL(2, ℝ))) hγ W hw
  have hN0 (p : Y) : H (0, p) = p := NativeFamily.contraction_zero _ _ _ _ p
  have hz0 (p : Y) : κ p ∈ L '' B ↔ nativeTubeHeight (γ p.1) (hγ p.1) (W p.1) p.2 = 0 := by
    constructor
    · intro hp
      rw [← hzero] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      exact (hκ.injective hqp) ▸ hq
    · intro hp
      rw [← hzero]
      exact ⟨p, hp, rfl⟩
  have hcB := finiteCut_physicalBoundary_closed Δ F z
  have hmeet : range L ∩ range R = L '' B :=
    (WP.Geometry.MetricDouble.whole_intersection B hcB).1
  have hClosed : IsClosed (range L) ∧ IsClosed (range R) :=
    WP.Geometry.MetricDouble.copies_closed B
  have hWhole : range L ∪ range R = univ := WP.Geometry.MetricDouble.whole_cover B
  have hBK : L '' B ⊆ K := by rw [← hzero]; exact image_subset_range _ _
  have hSeam : range L ∩ range R ⊆ K := hmeet ▸ hBK
  have hN1 (p : Y) : κ (H (1, p)) ∈ range L ∩ range R := by
    rw [hmeet]
    exact (hz0 (H (1, p))).mpr (NativeFamily.contraction_one_height _ _ _ _ p)
  have hNfix (s : unitInterval) (p : Y) (hp : κ p ∈ range L ∩ range R) : H (s, p) = p := by
    rw [hmeet] at hp
    exact NativeFamily.contraction_fixed _ _ _ _ s p ((hz0 p).mp hp)
  obtain ⟨HU, hU0, hU1, hUfix⟩ := exists_closed_side_contraction
    (range L) (range R) hClosed.1 hClosed.2 hWhole κ hκ hSeam H hN0 hN1 hNfix
  obtain ⟨HV, hV0, hV1, hVfix⟩ := exists_closed_side_contraction
    (range R) (range L) hClosed.2 hClosed.1 (by rw [union_comm]; exact hWhole) κ hκ
    (by rw [inter_comm]; exact hSeam) H hN0
    (fun p => ⟨(hN1 p).2, (hN1 p).1⟩)
    (fun s p hp => hNfix s p ⟨hp.2, hp.1⟩)
  let jL : (Q).Point → ↥(range L ∪ K) := fun x => ⟨L x, Or.inl (mem_range_self x)⟩
  let jR : (Q).Point → ↥(range R ∪ K) := fun x => ⟨R x, Or.inl (mem_range_self x)⟩
  have hL := Metric.toGlueL_isometry (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
  have hR := Metric.toGlueR_isometry (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
  have hjL : Isometry jL := fun x y => hL.edist_eq x y
  have hjR : Isometry jR := fun x y => hR.edist_eq x y
  have hU1j (p) : HU (1, p) ∈ range jL := by
    obtain ⟨x, hx⟩ := hU1 p
    exact ⟨x, Subtype.ext hx⟩
  have hV1j (p) : HV (1, p) ∈ range jR := by
    obtain ⟨x, hx⟩ := hV1 p
    exact ⟨x, Subtype.ext hx⟩
  have hUfixed (s p) (hp : p ∈ range jL) : HU (s, p) = p := by
    obtain ⟨x, rfl⟩ := hp
    exact hUfix s _ (mem_range_self x)
  have hVfixed (s p) (hp : p ∈ range jR) : HV (s, p) = p := by
    obtain ⟨x, rfl⟩ := hp
    exact hVfix s _ (mem_range_self x)
  obtain ⟨eU, hUsec, hUinv, hUend⟩ := exists_original_carrier_equiv
    jL hjL.isEmbedding HU hU0 hU1j hUfixed
  obtain ⟨eV, hVsec, hVinv, hVend⟩ := exists_original_carrier_equiv
    jR hjR.isEmbedding HV hV0 hV1j hVfixed
  let ek := hκ.isEmbedding.toHomeomorph
  have heval (p : K) : κ (ek.symm p) = p.val :=
    congrArg Subtype.val (ek.apply_symm_apply p)
  let HK : C(unitInterval × K, K) := {
    toFun := fun p => ⟨κ (H (p.1, ek.symm p.2)), mem_range_self _⟩
    continuous_toFun := by
      have hκc := hκ.continuous
      fun_prop }
  let jB : B → K := fun b => ⟨L b.val, hBK ⟨b.val, b.property, rfl⟩⟩
  have hjB : Isometry jB := fun b c => hL.edist_eq b.val c.val
  have hK0 (p : K) : HK (0, p) = p := by
    apply Subtype.ext
    change κ (H (0, ek.symm p)) = p.val
    rw [hN0, heval]
  have hK1j (p : K) : HK (1, p) ∈ range jB := by
    have hn := hN1 (ek.symm p)
    rw [hmeet] at hn
    obtain ⟨b, hb, heq⟩ := hn
    exact ⟨⟨b, hb⟩, Subtype.ext heq⟩
  have hKfixed (s p) (hp : p ∈ range jB) : HK (s, p) = p := by
    obtain ⟨b, rfl⟩ := hp
    apply Subtype.ext
    change κ (H (s, ek.symm (jB b))) = L b.val
    rw [hNfix, heval]
    rw [heval, hmeet]
    exact ⟨b.val, b.property, rfl⟩
  obtain ⟨eK, hKsec, hKinv, _hKend⟩ := exists_original_carrier_equiv
    jB hjB.isEmbedding HK hK0 hK1j hKfixed
  refine ⟨K, hκ.isOpen_range, hBK, hUo, hVo, hcover, hinter,
    HU, HV, eU, eV, eK, hU0, hV0, hUfix, hVfix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have heq := congrArg Subtype.val (hUend p)
    have hh := congrArg (WP.Geometry.MetricDouble.fold B) heq
    exact ((WP.Geometry.MetricDouble.fold_sides B).1 (eU p)).symm.trans hh
  · intro p
    have heq := congrArg Subtype.val (hVend p)
    have hh := congrArg (WP.Geometry.MetricDouble.fold B) heq
    exact ((WP.Geometry.MetricDouble.fold_sides B).2 (eV p)).symm.trans hh
  · intro x
    exact ⟨hUsec x, congrArg Subtype.val (hUinv x)⟩
  · intro x
    exact ⟨hVsec x, congrArg Subtype.val (hVinv x)⟩
  · intro b
    exact congrArg Subtype.val (hKinv b)
  · intro b p hp
    have hpb : p = jB b := Subtype.ext hp
    rw [hpb]
    exact hKsec b

/-- Empty boundary is the SAME single original P homeomorphism and χE=χQ, not a double2. -/
theorem actual_finiteCut_native_empty (hB : B = ∅) :
    ∃ e : ContinuousMap.HomotopyEquiv (Q).Point (S).Point,
      (∀ p, e p = finiteCutEvenIncludePoint Δ hf F hs hd z hz p) ∧
      finiteCutEvenBettiEuler Δ hf F hs hd z hz = finiteCutBettiEuler Δ hf F hs hd z hz := by
  let e := (finiteCutEvenEmptyEquiv Δ hf F hs hd z hz hB).toHomeomorph.toHomotopyEquiv
  exact ⟨e, fun _ => rfl, (finiteCutEvenEmpty_euler Δ hf F hs hd z hz hB).symm⟩

end WP.Geometry.HyperbolicModel.FiniteCut
