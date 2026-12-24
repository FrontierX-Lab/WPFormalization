import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedArrowOrientation

/-! A common neighborhood carrying all sheets that meet the target support. -/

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

open MeasureTheory
variable (R : P.Pairs) (i : Index Y) (v : Cutoff P) {x : Model d}

abbrev Branches (x : Model d) := Fibre R i v.target x v.support

variable (hx : x ∈ (P i).coordinates.domain)

def branchArrow (a : Branches R i v x) : Arrow R :=
  ⟨i,v.target,x,a.val.1,a.val.2,hx,v.inside a.property.1,a.property.2.1,a.property.2.2⟩

def branchValue (a : Branches R i v x) (z : Model d) : Values R i v.target :=
  ((branchArrow R i v hx a).branch.change z, (branchArrow R i v hx a).branch.point z)

theorem branchValue_germ (a : Branches R i v x) :
    ∀ᶠ z in 𝓝 x, branchValue R i v hx a z = branch hx v.inside a z := by
  let H := (branchArrow R i v hx a).branch
  let G := germ hx v.inside a
  have hp : ∀ᶠ z in 𝓝 x, H.point z = G.point z := by
    apply G.lift.unique (p := id) (c := H.point) tendsto_id
    · intro r
      have h : H.point x = a.val.2 := H.at_center
      rw [← h]
      exact ((show RegularNear _ x from H.regular x H.center).self_of_nhds r).continuousAt
    · filter_upwards [H.change.open_source.mem_nhds H.center] with z hz
      exact H.left z hz
  filter_upwards [hp,G.side,H.change.open_source.mem_nhds H.center] with z hz hG hH
  refine Prod.ext ((P v.target).coordinates.injOn (H.target (H.change.map_source hH)) hG.2.1 ?_) hz
  exact (H.right z hH).symm.trans ((congrArg (· ≫ (R i v.target).span.right) hz).trans hG.2.2)

abbrev Cutoff.realSupport (u : Cutoff P) : Set (RealModel d) := complexify d ⁻¹' u.support

abbrev Cutoff.realWeight (u : Cutoff P) : RealModel d → ℝ := u.weight ∘ complexify d

theorem Cutoff.compactReal (u : Cutoff P) : IsCompact u.realSupport :=
  (complexify d).toHomeomorph.isCompact_preimage.mpr u.compact

def realMass (z : RealModel d) : ℝ := mass R v i (complexify d z)

abbrev sheetMove (a : Branches R i v x) := (branchArrow R i v hx a).homeo

def GoodAt (z : RealModel d) : Prop :=
  (∀ a, z ∈ (sheetMove R i v hx a).source) ∧
  Function.Injective (fun a => branchValue R i v hx a (complexify d z)) ∧
  (∀ b ∈ Fibre R i v.target (complexify d z) v.support,
    ∃ a, b = branchValue R i v hx a (complexify d z)) ∧
  realMass R i v z = ∑ᶠ a, v.realWeight (sheetMove R i v hx a z)

omit hx in
theorem good_near {z : RealModel d} (hz : complexify d z ∈ (P i).coordinates.domain) :
    ∀ᶠ w in 𝓝 z, GoodAt R i v hz w := by
  let _ : Finite (Branches R i v (complexify d z)) := fibre_finite R hz v.compact v.inside
  have ht := (complexify d).continuous.tendsto z
  have h : ∀ᶠ y in 𝓝 (complexify d z), ∀ a, branchValue R i v hz a y = branch hz v.inside a y :=
    eventually_all.mpr (branchValue_germ R i v hz)
  have h' : ∀ᶠ w in 𝓝 z, ∀ a, w ∈ (sheetMove R i v hz a).source := by
    apply eventually_all.mpr
    intro a
    apply (sheetMove R i v hz a).open_source.eventually_mem
    rw [sheetMove,Arrow.homeo_source]
    exact (branchArrow R i v hz a).branch.center
  have he := trace_local (R := R) hz v.compact v.inside (fun a => v.weight a.1)
    (fun _ => v.supported _)
  filter_upwards [h',ht.eventually h,ht.eventually he,
    ht.eventually (branches_cover R hz v.compact v.inside),
    ht.eventually (branch_injective R hz v.compact v.inside)] with w h1 h2 h3 h4 h5
  refine ⟨h1, ?_, ?_, h3.trans ?_⟩
  · exact fun a b e => h5 ((h2 a).symm.trans (e.trans (h2 b)))
  · intro b hb
    obtain ⟨a,ha⟩ := h4 b hb
    exact ⟨a,ha.trans (h2 a).symm⟩
  · refine finsum_congr fun a => ?_
    rw [← h2]
    change _ = v.weight (complexify d ((complexify d).symm
      ((branchValue R i v hz a (complexify d w)).1)))
    rw [ContinuousLinearEquiv.apply_symm_apply]

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
