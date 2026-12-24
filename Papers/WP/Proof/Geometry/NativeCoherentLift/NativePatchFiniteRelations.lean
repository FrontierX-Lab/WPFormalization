import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeRadiusPatch
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletRegularRadii
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.Exhaustion

/-! Finite original projective multiplication relations are already true
in one proper regular radius patch of the same noncompact quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CompactTopology

private def restrictNativeLoop {X : Type*} [TopologicalSpace X] {P : Set X} (x : P)
    (p : Path x.val x.val) (hp : ∀ t, p t ∈ P) : Path x x where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem restrictNativeLoop_map {X : Type*} [TopologicalSpace X] {P : Set X} (x : P)
    (p : Path x.val x.val) (hp : ∀ t, p t ∈ P) :
    (restrictNativeLoop x p hp).map (continuous_subtype_val : Continuous (Subtype.val : P → X)) = p := by
  ext t
  rfl

private def restrictNativeLoopHomotopy {X : Type*} [TopologicalSpace X] {P : Set X} {x : P}
    (p q : Path x x)
    (H : (p.map (continuous_subtype_val : Continuous (Subtype.val : P → X))).Homotopy
      (q.map (continuous_subtype_val : Continuous (Subtype.val : P → X))))
    (hH : ∀ z, H z ∈ P) : p.Homotopy q where
  toFun z := ⟨H z, hH z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.map_zero_left t)
  map_one_left t := Subtype.ext (H.map_one_left t)
  prop' s t ht := Subtype.ext (H.prop' s t ht)

open Classical in
def nativeFiniteMulSymbols {G : Type*} [Group G] (F : Finset G) : Finset G :=
  F ∪ (F.product F).image (fun x => x.1*x.2)

open Classical in
def nativeFiniteMulFactor {G : Type*} [Group G] {F : Finset G} (a : F) : nativeFiniteMulSymbols F :=
  ⟨a.val, Finset.mem_union_left _ a.property⟩

open Classical in
def nativeFiniteMulProduct {G : Type*} [Group G] {F : Finset G} (a b : F) : nativeFiniteMulSymbols F :=
  ⟨a.val*b.val, Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a.val,b.val), Finset.mem_product.mpr ⟨a.property,b.property⟩, rfl⟩)⟩

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)

/-- The original based loops and all their relevant multiplication
homotopies lie in one actual proper regular radius patch. -/
theorem exists_nativeRegularPatch_finite_mul_relations (F : Finset Γ)
    (hNC : ¬ CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))) :
    ∃ (r : ℝ) (hr : 0 < r), nativeRadiusPatch Γ hTF r ≠ univ ∧
      (∀ a b : Γ, a ≠ b → dist (a • UpperHalfPlane.I) (b • UpperHalfPlane.I) ≠ 2 * r) ∧
      (∀ a b c : Γ, a ≠ b → a ≠ c → b ≠ c → ∀ x : ℍ,
        ¬ (dist x (a • UpperHalfPlane.I) = r ∧ dist x (b • UpperHalfPlane.I) = r ∧
          dist x (c • UpperHalfPlane.I) = r)) ∧
      ∃ β : nativeFiniteMulSymbols F → FundamentalGroup (nativeRadiusPatch Γ hTF r)
          (nativeRadiusPatchRoot Γ hTF r hr.le),
        (∀ a, nativeRadiusPatchDeckHom Γ hTF r hr.le (β a) = a.val) ∧
        ∀ a b : F, β (nativeFiniteMulProduct a b) = β (nativeFiniteMulFactor a) * β (nativeFiniteMulFactor b) := by
  classical
  let S := nativeSurfaceGroup Γ hTF
  let x := projection S UpperHalfPlane.I
  let e := nativeSurface_fundamentalGroup Γ hTF UpperHalfPlane.I
  have hPath (a : Γ) : ∃ p : Path x x, Path.Homotopic.Quotient.mk p = (e.symm a).toPath :=
    Quotient.mk_surjective _
  choose p hp using hPath
  have hHom (a b : F) : Nonempty (((p b.val).trans (p a.val)).Homotopy (p (a.val*b.val))) := by
    apply Path.Homotopic.Quotient.exact
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p a.val)) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p b.val)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p (a.val*b.val)))
    rw [hp, hp, hp, map_mul]
  let H (a b : F) := Classical.choice (hHom a b)
  let corners : Set (OrbitSurface S) := ⋃ a : nativeFiniteMulSymbols F, range (p a.val)
  let links : Set (OrbitSurface S) := ⋃ a : F, ⋃ b : F, range (H a b)
  have hCorners : IsCompact corners := isCompact_iUnion fun a => isCompact_range (p a.val).continuous
  have hLinks : IsCompact links := isCompact_iUnion fun a => isCompact_iUnion fun b =>
    isCompact_range (H a b).continuous
  obtain ⟨n, hn⟩ := compact_subset_openPatchImage S (hCorners.union hLinks)
  obtain ⟨r, hnr, hPair, hTriples⟩ := exists_nativeDirichlet_radius_without_degenerate_contacts Γ hTF (n : ℝ)
  have hr : 0 < r := (Nat.cast_nonneg n).trans_lt hnr
  let P := nativeRadiusPatch Γ hTF r
  let x' := nativeRadiusPatchRoot Γ hTF r hr.le
  have hP : openPatchImage S n ⊆ P := (openPatchImage_subset_closed S n).trans
    (image_mono (closedBall_subset_closedBall hnr.le))
  have hpP (a : nativeFiniteMulSymbols F) (t : I) : p a.val t ∈ P :=
    hP (hn (Or.inl (mem_iUnion.mpr ⟨a, mem_range_self t⟩)))
  have hHP (a b : F) (z : I × I) : H a b z ∈ P :=
    hP (hn (Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_range_self z⟩⟩)))
  let q (a : nativeFiniteMulSymbols F) := restrictNativeLoop x' (p a.val) (hpP a)
  let β (a : nativeFiniteMulSymbols F) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q a))
  have hMap (a : nativeFiniteMulSymbols F) :
      (q a).map (continuous_subtype_val : Continuous (Subtype.val : P → OrbitSurface S)) = p a.val :=
    restrictNativeLoop_map x' (p a.val) (hpP a)
  refine ⟨r, hr, ?_, hPair, hTriples, β, ?_, ?_⟩
  · intro he
    exact hNC ⟨he ▸ (isCompact_closedBall _ _).image (continuous_projection S)⟩
  · intro a
    change e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((q a).map (continuous_subtype_val : Continuous (Subtype.val : P → OrbitSurface S))))) = a.val
    rw [hMap, hp]
    exact e.apply_symm_apply a.val
  · intro a b
    let qA := q (nativeFiniteMulFactor a)
    let qB := q (nativeFiniteMulFactor b)
    let qAB := q (nativeFiniteMulProduct a b)
    have hIncl : ((qB.trans qA).map
        (continuous_subtype_val : Continuous (Subtype.val : P → OrbitSurface S))) = (p b.val).trans (p a.val) := by
      rw [Path.map_trans, hMap, hMap]
      rfl
    have hIncl' : qAB.map (continuous_subtype_val : Continuous (Subtype.val : P → OrbitSurface S)) = p (a.val*b.val) :=
      hMap (nativeFiniteMulProduct a b)
    let hActual : ((qB.trans qA).map (continuous_subtype_val : Continuous (Subtype.val : P → OrbitSurface S))).Homotopy
        (qAB.map (continuous_subtype_val : Continuous (Subtype.val : P → OrbitSurface S))) :=
      H a b |>.cast hIncl.symm hIncl'.symm
    have hActualP (z : I × I) : hActual z ∈ P := hHP a b z
    have hLift := restrictNativeLoopHomotopy (qB.trans qA) qAB hActual hActualP
    exact (Path.Homotopic.Quotient.eq.mpr ⟨hLift⟩).symm

#print axioms exists_nativeRegularPatch_finite_mul_relations

end WP.V5.Stage1.CoherentLift
