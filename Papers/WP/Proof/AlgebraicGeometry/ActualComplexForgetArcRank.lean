import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcDifferential

/-! First derivatives of the two comparison arrows on the collision locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Arc

open PencilSlice

theorem chart_speed {T X Y : Scheme.{0}} [IsAffine T] {p : X ⟶ k} {q : Y ⟶ k}
    (A : LocalChart p e) (B : LocalChart q d)
    (l : T ⟶ X) [Etale l] (r : T ⟶ Y) (f : Model e → Model d)
    {z : Model e} {s : Model e → Point T} (hs : AnalyticPoints s z)
    (hf : DifferentiableAt ℂ f z)
    (he : ∀ᶠ w in 𝓝 z, w ∈ A.domain ∧ f w ∈ B.domain ∧
      s w ≫ l = A.point w ∧ s w ≫ r = B.point (f w))
    (y : Jet.D ⟶ T) (hy : Jet.red ≫ y = s z) (hb : (y ≫ l) ≫ p = Jet.base) :
    speed (y ≫ r ≫ B.projection) = fderiv ℂ f z (speed (y ≫ l ≫ A.projection)) := by
  let _ := A.etale
  refine differentiate (l ≫ A.projection) (r ≫ B.projection) f hs hf ?_ ?_ y hy ?_
  · filter_upwards [he] with w hw
    rw [← Category.assoc,hw.2.2.1,A.section_eq _ hw.1]
  · filter_upwards [he] with w hw
    rw [← Category.assoc,hw.2.2.2,B.section_eq _ hw.2.1]
  rw [Category.assoc,A.base,← Category.assoc,hb]

variable {P : Pieces Y d} {Q : Pieces Z e}

theorem collision_rank (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (hZ : chartAtlas Z) (U : P.Pairs)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (t : Fin n) (h : Projection.collides (stableSystem hr) Q i t z) :
    Function.Surjective (fderiv ℂ (F.onChart i) z) := by
  let j := F.onIndex i
  let x := F.onChart i z
  let A := (Q i).coordinates
  let B := (P j).coordinates
  let C := (F i).chart.span
  let L := (U j j).span
  have hx : x ∈ (P j).coordinates.domain := F.mapsChart i hz
  have hK : ({x} : Set (Model d)) ⊆ (P j).coordinates.domain := Set.singleton_subset_iff.mpr hx
  let I := ↥(Pieces.Fibre U j j x {x})
  let _ : Finite I := fibre_finite U hx isCompact_singleton hK
  let G := fun a : I => fderiv ℂ (Pieces.germ hx hK a).arrow x
  apply full _ G
  intro v
  obtain ⟨y,w,hy,hyb,hc,hw,hv,hwb⟩ := projected hr F hZ U i hz t h v
  let _ := (U j j).affine
  let _ := (U j j).left
  let _ := (F i).chart.etale
  have hl : (Jet.red ≫ w) ≫ L.left = B.point x := by
    rw [Category.assoc,← hc,← Category.assoc,hy]
    exact (F i).right z hz
  let a : I := ⟨(x,Jet.red ≫ w),Set.mem_singleton _,hl,hw⟩
  let H := Pieces.germ hx hK a
  have hy' := chart_speed A B C.left C.right (F.onChart i) ((F i).regular z hz)
    (F.analytic i z hz).differentiableAt (by
      filter_upwards [A.isOpen.mem_nhds hz] with u hu
      exact ⟨hu,F.mapsChart i hu,(F i).left u hu,(F i).right u hu⟩) y hy hyb
  have hw' := chart_speed B B L.left L.right H.arrow H.lift.analytic
    H.analytic.differentiableAt (by
      filter_upwards [H.side,H.lift.projects] with u hu hg
      exact ⟨hu.1,hu.2.1,hg,hu.2.2⟩) w H.lift.at_center.symm hwb
  rw [hv,speed_line,← Category.assoc w L.left,← hc,Category.assoc,hy'] at hw'
  exact ⟨a,_,hw'.symm⟩

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
