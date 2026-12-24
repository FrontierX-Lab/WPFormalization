import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRelativeLine

/-! Relative étale line coordinates at a retained section and its moving lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

theorem line_open [IsAffine S] [IsLocallyNoetherian S] (x : Point F.prestable.curve)
    (hs : x o ∈ (p).smoothLocus) :
    ∃ (A R : CommRingCat.{0}) (j : Spec A ⟶ F.prestable.curve) (m : Point (Spec A))
      (n : Spec A ⟶ line R) (v : Spec R ⟶ S),
      IsOpenImmersion j ∧ Etale n ∧ IsOpenImmersion v ∧ m ≫ j = x ∧
        j ≫ p = n ≫ foot R ≫ v ∧ Smooth (j ≫ p) := by
  obtain ⟨Y,q,t,ht,hq,hq'⟩ := smooth_lift F x hs
  obtain ⟨U,hU,V,hV,hx,hle,h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 1) (f := q ≫ p) t
  obtain ⟨a,ha,ha'⟩ := h.exists_etale_mvPolynomial
  let n := sp a
  let _ : Etale n := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ha'
  let j := hV.fromSpec ≫ q
  have h₀ : x o ∈ Set.range j := by
    have h' : t ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
    obtain ⟨u,hu⟩ := h'
    exact ⟨u,by rw [Scheme.Hom.comp_apply,hu,ht]⟩
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨m,hm,_⟩ := actualEtale_lift_algebraicallyClosedPoint j x u hu
  refine ⟨Γ(Y,V),Γ(S,U),j,m,n,hU.fromSpec,inferInstance,inferInstance,inferInstance,hm,?_,?_⟩
  · unfold j n foot sp
    rw [Category.assoc,← Category.assoc (Spec.map _),← Spec.map_comp]
    rw [← hU.SpecMap_appLE_fromSpec (q ≫ p) hV hle]
    exact congrArg (fun v => Spec.map v ≫ hU.fromSpec) (CommRingCat.hom_ext ha.symm)
  let _ := SmoothOfRelativeDimension.smooth 1 (q ≫ p)
  rw [Category.assoc]
  infer_instance

theorem moving_mark [IsAffine S] (j : Z ⟶ F.prestable.curve) [IsOpenImmersion j] (m : Point Z)
    (i : Fin n) (he : m ≫ j = (m ≫ j ≫ p) ≫ F.prestable.marks i) :
    ∃ t : Point S → Point Z, t (m ≫ j ≫ p) = m ∧
      ∀ᶠ s in around (m ≫ j ≫ p), t s ≫ j = s ≫ F.prestable.marks i ∧
        PointLimit t (around s) (t s) ∧
        ∀ (a : ℂ → Point S) (z : ℂ), a z = s → AnalyticPoints a z → AnalyticPoints (t ∘ a) z := by
  let k := F.prestable.marks i
  let w := pullback.lift m (m ≫ j ≫ p) he
  obtain ⟨B,l,hl,b,hb⟩ := Scheme.exists_Spec_apply_eq (w o)
  obtain ⟨u,hu,_⟩ := actualEtale_lift_algebraicallyClosedPoint l w b hb
  let e := l ≫ pullback.snd j k
  let r := l ≫ pullback.fst j k
  have h : u ≫ e = m ≫ j ≫ p := by rw [← Category.assoc,hu]; exact pullback.lift_snd _ _ _
  obtain ⟨T,hT,ht,_⟩ := affine_branch e u
  rw [h] at hT ht
  refine ⟨fun s => T s ≫ r,?_,?_⟩
  · change T (m ≫ j ≫ p) ≫ r = m
    rw [hT,← Category.assoc,hu]
    exact pullback.lift_fst _ _ _
  filter_upwards [ht] with s hs
  refine ⟨?_,hs.2.1.comp r,fun a z ha ha' => (hs.2.2 a z ha ha').comp r⟩
  change (T s ≫ l ≫ pullback.fst j k) ≫ j = s ≫ k
  rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc l,
    ← Category.assoc (T s),hs.1]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
