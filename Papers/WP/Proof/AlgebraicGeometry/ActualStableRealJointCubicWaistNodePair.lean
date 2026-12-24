import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistNodeChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVertical

/-! The marked section supplies a right inverse of the base projection in local charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Tail SepTree.Cutting
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {j : Index Y} {x : Model d}

local notation "Y₀" => Pieces.family P j
local notation "X" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "C" => FramedChart.coordinates (P j)

variable {U : Scheme.{0}} [IsAffine U] (u : U ⟶ (P.family j).family.prestable.curve)
    [IsOpenImmersion u]
    (A : LocalChart (u ≫ (P.family j).family.prestable.projection ≫ (P.family j).ground)
      (d + 1)) {z : Model (d + 1)}

theorem Patch.marked_pair (hx : x ∈ (P j).coordinates.domain)
    (t : Fin n) (hz : z ∈ A.domain) (he : A.point z ≫ u = (C).point x ≫ (mark) t) :
    ∃ p : OpenPartialHomeomorph (Model (d + 1)) (Model d × ℂ),
      p z = (x, 0) ∧ z ∈ p.source ∧ AnalyticAt ℂ p z ∧ AnalyticAt ℂ p.symm (x, 0) ∧
      ∀ᶠ a in 𝓝 z, a ∈ A.domain ∧ (p a).1 ∈ (C).domain ∧
        (A.point a ≫ u) ≫ pr = (C).point (p a).1 := by
  let _ := (P j).affine
  let f := fun a => (C).read (A.point a ≫ u ≫ pr)
  have hv := (A.analytic z hz).comp (u ≫ pr)
  have hf : AnalyticAt ℂ f z := (C).read_analytic hv
  have he' : A.point z ≫ u ≫ pr = (C).point x := by
    rw [← Category.assoc,he,Category.assoc,(Y₀).family.prestable.section_eq]
    exact Category.comp_id _
  have hg : ∀ᶠ a in 𝓝 z, (A.point a ≫ u ≫ pr) ≫ (Y₀).ground = 𝟙 _ := by
    filter_upwards [A.isOpen.eventually_mem hz] with a ha
    rw [Category.assoc,Category.assoc]
    exact A.ground_eq ha
  have hq := (C).recovers hv hg hx he'
  obtain ⟨v,hv,hv₀,hv'⟩ := Position.open_read ((mark) t) u ((C).analytic _ hx) he.symm
  let s := fun b => A.read (v b)
  have hs : AnalyticAt ℂ s x := A.read_analytic hv
  have hs₀ : s x = z := by rw [show s x = A.read (v x) from rfl,hv₀,A.read_point hz]
  have hg' : ∀ᶠ b in 𝓝 x, v b ≫ u ≫ pr ≫ (Y₀).ground = 𝟙 _ := by
    filter_upwards [(C).isOpen.eventually_mem hx,hv'] with b hb hb'
    rw [← Category.assoc,hb',Category.assoc,← Category.assoc ((mark) t),
      (Y₀).family.prestable.section_eq,Category.id_comp]
    exact (C).ground_eq hb
  have hi : f ∘ s =ᶠ[𝓝 x] id := by
    filter_upwards [(C).isOpen.eventually_mem hx,hv',A.recovers hv hg' hz hv₀] with b hb hb' ha
    change (C).read (A.point (A.read (v b)) ≫ u ≫ pr) = b
    rw [← ha.2,← Category.assoc,hb',Category.assoc,(Y₀).family.prestable.section_eq,
      Category.comp_id,(C).read_point hb]
  obtain ⟨p,hp,hp₀,hz',ha,hb⟩ := Transverse.section_inverse hf hs hs₀ hi
  refine ⟨p,hp₀,hz',ha,hb,?_⟩
  filter_upwards [A.isOpen.eventually_mem hz,hq] with a hy h
  rw [hp,Category.assoc]
  exact ⟨hy,h.1,h.2⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
