import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.Embedding
import Mathlib.Topology.Connected.Basic

noncomputable section
universe u v x i
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCollar
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.V5.Stage1.CollarLifted WP.V5.Stage1.NativeCyclic WP.V5.Stage1.NativeSeparation

/-- A connected set in a pairwise equal-or-disjoint open cover stays in the
member that it meets. This is a general topology lemma, not a lift assumption. -/
lemma preconnected_subset_open_member {X : Type x} [TopologicalSpace X] {I : Type i}
    (U : I → Set X) (hopen : ∀ j, IsOpen (U j))
    (hdis : ∀ j k, U j=U k ∨ Disjoint (U j) (U k))
    (s : Set X) (hs : IsPreconnected s) (hcover : s ⊆ ⋃ j, U j)
    (j : I) (hmeet : (s ∩ U j).Nonempty) : s ⊆ U j := by
  classical
  let V := ⋃ k ∈ {k | U k ≠ U j}, U k
  have hV : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen k
  have hd : Disjoint (U j) V := by
    apply Set.disjoint_left.mpr
    intro z hz hzV
    obtain ⟨k,hk,hzk⟩ := mem_iUnion₂.mp hzV
    rcases hdis k j with heq | hd
    · exact hk heq
    · exact Set.disjoint_left.mp hd hzk hz
  have hsub : s ⊆ U j ∪ V := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hz)
    by_cases heq : U k=U j
    · exact Or.inl (heq ▸ hk)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,heq,hk⟩)
  exact hs.subset_left_of_subset_union (hopen j) hV hd hsub hmeet

lemma original_axis_zpow_image (B : BorderedGeometry.{u,v}) (α : B.curves.Primitive)
    (n : ℤ) :
    (fun z : ℍ => ((B.curves.representative α).deck^n).val z) ''
      range (B.curves.representative α).axis = range (B.curves.representative α).axis := by
  let : MulAction B.surface.Γ ℍ := {
    smul := fun δ z => δ.val z
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  ext z
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t+(n : ℝ)*B.curves.length α,
      (group_zpow_axis (B.curves.representative α).deck
        (B.curves.representative α).axis (B.curves.length α)
        (B.curves.representative α).translates n t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨(B.curves.representative α).axis (t-(n : ℝ)*B.curves.length α),
      mem_range_self _,?_⟩
    change (B.curves.representative α).deck^n •
      (B.curves.representative α).axis (t-(n : ℝ)*B.curves.length α) =
      (B.curves.representative α).axis t
    rw [group_zpow_axis (B.curves.representative α).deck
      (B.curves.representative α).axis (B.curves.length α)
      (B.curves.representative α).translates]
    congr 1
    ring

lemma original_tube_zpow_invariant (B : BorderedGeometry.{u,v}) (α : B.curves.Primitive)
    (n : ℤ) (z : ℍ) :
    infDist (((B.curves.representative α).deck^n).val z)
        (range (B.curves.representative α).axis) =
      infDist z (range (B.curves.representative α).axis) := by
  conv_lhs => rw [←original_axis_zpow_image B α n]
  exact Metric.infDist_image ((B.curves.representative α).deck^n).val.isometry

/-- The original source tube has exactly the actual deck translates as its
upstairs preimage. No arbitrary covering or path-lift interface is used. -/
lemma source_tube_mem_iff (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (α : B.curves.Primitive) (w : ℝ) (z : ℍ) :
    infDist (B.surface.project z) (B.curves.trace α) < w ↔
      ∃ δ : B.surface.Γ, infDist (δ.val z) (range (B.curves.representative α).axis) < w := by
  constructor
  · intro hz
    have hm : B.surface.project z ∈ B.surface.project ''
        {q : ℍ | infDist q (range (B.curves.representative α).axis) < w} := by
      rw [actual_source_tube_image B.surface hc _ (range_nonempty _) w]
      exact hz
    obtain ⟨q,hq,he⟩ := hm
    obtain ⟨δ,hδ⟩ := (B.surface.fibers z (hc ▸ mem_univ _) q (hc ▸ mem_univ _)).mp he.symm
    exact ⟨δ,hδ ▸ hq⟩
  · rintro ⟨δ,hδ⟩
    have he : B.surface.project z=B.surface.project (δ.val z) :=
      (B.surface.fibers z (hc ▸ mem_univ _) _ (hc ▸ mem_univ _)).mpr ⟨δ,rfl⟩
    rw [he]
    have hm : B.surface.project (δ.val z) ∈ B.surface.project ''
        {q : ℍ | infDist q (range (B.curves.representative α).axis) < w} :=
      Set.mem_image_of_mem B.surface.project hδ
    rw [actual_source_tube_image B.surface hc _ (range_nonempty _) w] at hm
    exact hm

/-- The actual standard tube translates are equal or disjoint, with their
cyclic stabilizers derived from simplicity and sharp width separation. -/
lemma source_tube_preimages_eq_or_disjoint (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (δ η : B.surface.Γ) :
    let U := {z : ℍ | infDist z (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2))}
    δ.val ⁻¹' U = η.val ⁻¹' U ∨ Disjoint (δ.val ⁻¹' U) (η.val ⁻¹' U) := by
  dsimp only
  by_cases hd : Disjoint (δ.val ⁻¹' {z : ℍ | infDist z (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2))})
      (η.val ⁻¹' {z : ℍ | infDist z (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2))})
  · exact Or.inr hd
  left
  obtain ⟨z,hz,hηz⟩ := Set.not_disjoint_iff.mp hd
  have hact (q : ℍ) : (η*δ⁻¹).val (δ.val q)=η.val q := by
    change η.val (δ.val.symm (δ.val q))=η.val q
    rw [IsometryEquiv.symm_apply_apply]
  obtain ⟨n,hn⟩ := source_simple_tube_identification_is_power B α hsimple (η*δ⁻¹)
    (δ.val z) hz (by rw [hact]; exact hηz)
  ext q
  have hi := original_tube_zpow_invariant B α n (δ.val q)
  rw [←hn,hact] at hi
  change infDist (δ.val q) _ < _ ↔ infDist (η.val q) _ < _
  rw [hi]

end WP.V5.Stage1.ConnectedCollar
