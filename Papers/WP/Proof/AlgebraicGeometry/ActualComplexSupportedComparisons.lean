import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFiniteComparisonLimits

/-! Over a fixed source point only finitely many comparisons land in a
compact subset of a second coordinate chart. Near the source every such
comparison lies on a branch through one of the original points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

abbrev Values (R : P.Pairs) (i j : Index Y) := Model d × Point (R i j).W

def Fibre (R : P.Pairs) (i j : Index Y) (x : Model d) (K : Set (Model d)) :
    Set (Values R i j) := {a | a.1 ∈ K ∧
      a.2 ≫ (R i j).span.left = (P i).coordinates.point x ∧
      a.2 ≫ (R i j).span.right = (P j).coordinates.point a.1}

def germ (hx : x ∈ (P i).coordinates.domain) (hK : K ⊆ (P j).coordinates.domain)
    (a : Fibre R i j x K) : ArrowGerm (P i).coordinates (P j).coordinates
      (R i j).span.left (R i j).span.right a.val.2 x a.val.1 := by
  let _ := (R i j).affine
  let _ := (P i).affine
  let _ := (P j).affine
  let _ := (R i j).left
  exact (ArrowGerm.exists_at (R i j).span.comm hx (hK a.property.1)
    a.property.2.1 a.property.2.2).some

def branch (hx : x ∈ (P i).coordinates.domain) (hK : K ⊆ (P j).coordinates.domain)
    (a : Fibre R i j x K) (z : Model d) : Values R i j :=
  ((germ hx hK a).arrow z, (germ hx hK a).point z)

theorem branch_center (hx : x ∈ (P i).coordinates.domain)
    (hK : K ⊆ (P j).coordinates.domain) (a : Fibre R i j x K) :
    branch hx hK a x = a.val :=
  Prod.ext (germ hx hK a).center (germ hx hK a).lift.at_center

theorem branch_limit (hx : x ∈ (P i).coordinates.domain) (hc : IsCompact K)
    (hK : K ⊆ (P j).coordinates.domain) {A : Type} {l : Ultrafilter A}
    {u : A → Model d} {v : A → Values R i j}
    (hu : Tendsto u l (𝓝 x)) (hv : ∀ᶠ z in (l : Filter A), v z ∈ Fibre R i j (u z) K) :
    ∃ a : Fibre R i j x K, ∀ᶠ z in (l : Filter A), v z = branch hx hK a (u z) := by
  let _ := (R i j).affine
  let _ := (P i).affine
  let _ := (P j).affine
  let _ := (R i j).finite
  obtain ⟨y, hy, ht⟩ := ultralimit_of_mem (f := fun z => (v z).1) hc (hv.mono fun _ h => h.1)
  have hl : PointLimit (fun z => (v z).2 ≫ (R i j).span.left) l ((P i).coordinates.point x) := by
    intro r
    apply (((show RegularNear _ x from (P i).coordinates.analytic x hx).self_of_nhds r
      ).continuousAt.tendsto.comp hu).congr'
    filter_upwards [hv] with z hz
    rw [hz.2.1]
    rfl
  have hr : PointLimit (fun z => (v z).2 ≫ (R i j).span.right) l
      ((P j).coordinates.point y) := by
    intro r
    apply (((show RegularNear _ y from (P j).coordinates.analytic y (hK hy)).self_of_nhds r
      ).continuousAt.tendsto.comp ht).congr'
    filter_upwards [hv] with z hz
    rw [hz.2.2]
    rfl
  have h := finite_pair_limit (W := (R i j).W) (w := fun z => (v z).2)
    (l := l) (x := (P i).coordinates.point x) (y := (P j).coordinates.point y)
    (R i j).span.overPair.hom
  rw [(R i j).span.over_left, (R i j).span.over_right] at h
  obtain ⟨w, hw, hw₁, hw₂⟩ := h hl hr
  let a : Fibre R i j x K := ⟨(y, w), hy, hw₁, hw₂⟩
  let G := germ hx hK a
  have he : ∀ᶠ z in (l : Filter A), (v z).2 = G.point (u z) := by
    exact G.lift.unique (c := fun z => (v z).2) hu hw
      (hv.mono fun _ h => h.2.1)
  refine ⟨a, ?_⟩
  filter_upwards [hv, he, hu.eventually G.side] with z hz hz' hG
  refine Prod.ext ((P j).coordinates.injOn (hK hz.1) hG.2.1 ?_) hz'
  rw [← hz.2.2, hz', hG.2.2]
  rfl

theorem fibre_finite (R : P.Pairs) (hx : x ∈ (P i).coordinates.domain) (hc : IsCompact K)
    (hK : K ⊆ (P j).coordinates.domain) : Finite (Fibre R i j x K) := by
  by_contra h
  let _ : Infinite (Fibre R i j x K) := ⟨h⟩
  let l := hyperfilter (Fibre R i j x K)
  obtain ⟨a, ha⟩ := branch_limit (l := l) (u := fun _ => x) (v := fun z => z.val)
    hx hc hK tendsto_const_nhds (Eventually.of_forall fun z => z.property)
  apply (Set.finite_singleton a).notMem_hyperfilter
  exact ha.mono fun z hz => Subtype.ext (hz.trans (branch_center hx hK a))

theorem branches_cover (R : P.Pairs) (hx : x ∈ (P i).coordinates.domain) (hc : IsCompact K)
    (hK : K ⊆ (P j).coordinates.domain) :
    ∀ᶠ z in 𝓝 x, ∀ b ∈ Fibre R i j z K, ∃ a : Fibre R i j x K, b = branch hx hK a z := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra h
  have bad : ∀ᶠ z in (l : Filter _),
      ∃ b ∈ Fibre R i j z K, ∀ a : Fibre R i j x K, b ≠ branch hx hK a z := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr h] with z hz
    change ¬ ∀ b ∈ Fibre R i j z K, ∃ a : Fibre R i j x K, b = branch hx hK a z at hz
    push Not at hz
    exact hz
  let Q (z : Model d) (b : Values R i j) := b ∈ Fibre R i j z K ∧
    ∀ a : Fibre R i j x K, b ≠ branch hx hK a z
  have hne := bad.exists
  let _ : Nonempty (Values R i j) := ⟨hne.choose_spec.choose⟩
  let b (z : Model d) := if h : ∃ t, Q z t then h.choose else Classical.arbitrary _
  have hb : ∀ᶠ z in (l : Filter _), Q z (b z) := by
    filter_upwards [bad] with z hz
    have ht : ∃ t, Q z t := hz
    simpa only [b, dite_eq_left ht] using ht.choose_spec
  obtain ⟨a, ha⟩ := branch_limit (l := l) (u := id) (v := b) hx hc hK
    (tendsto_id.mono_left hl) (hb.mono fun _ ht => ht.1)
  obtain ⟨z, hz, he⟩ := (hb.and ha).exists
  exact hz.2 a he

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
