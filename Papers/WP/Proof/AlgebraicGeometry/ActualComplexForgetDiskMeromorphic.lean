import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCentreEquality

/-! A signed expression for the canonical section at every disk centre. -/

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

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open WP.AlgebraicGeometry.CurveGenus SignedDegree

open WP.Geometry WP.Geometry.ModuleHomSheaf Moving.Radial
variable [X.IsSeparated] (A : ∀ y : X, ActualRelativeCanonicalModuleFrame p y)
    (i j : X)


theorem ratio_one (hx : ⊤ ≤ D.point x ⁻¹ᵁ (A i).originalOpen) :
    D.ratio A i i x = 1 := by
  rw [D.read_ratio A i i le_rfl le_rfl hx]
  unfold coefficient
  rw [LinearEquiv.apply_symm_apply,map_one]

variable {A i j} (B : Differential A j)

def places (a : Fin B.size) : Point X := (B.localExpression a).s

def indices (a : Fin B.size) : ℤ := (B.localExpression a).order

theorem places_injective : Function.Injective (places B) := by
  intro a b h
  apply B.point.injective
  apply Subtype.ext
  rw [← (B.localExpression a).point,← (B.localExpression b).point]
  exact congrArg (fun y : Point X => y (IsLocalRing.closedPoint ℂ)) h

open scoped Classical in
def atPoint (s : Point X) : ℤ :=
  ∑ a, if s = places B a then indices B a else 0

theorem local_expression :
    ∃ (r : X) (u : ℂ → ℂ), (⊤ ≤ D.point 0 ⁻¹ᵁ (A r).originalOpen) ∧
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
        (⊤ ≤ D.point z ⁻¹ᵁ (A j).originalOpen) ∧
        D.ratio A r j z =
          localSection u (atPoint B (D.point 0)) z := by
  classical
  let w := D.point 0 (IsLocalRing.closedPoint ℂ)
  have hi (t : X) (h : w ∈ (A t).originalOpen) :
      ⊤ ≤ D.point 0 ⁻¹ᵁ (A t).originalOpen := by
    intro z _
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    exact h
  by_cases hw : w ∈ (A j).originalOpen
  · have ha := hi j hw
    have hm : atPoint B (D.point 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply ite_eq_right
      intro he
      have he' : w = (B.point a).val :=
        (congrArg (fun y : Point X => y (IsLocalRing.closedPoint ℂ)) he).trans
          (B.localExpression a).point
      exact (B.point a).property (he' ▸ hw)
    refine ⟨j,fun _ => 1,ha,analyticAt_const,one_ne_zero,?_⟩
    filter_upwards [D.on_open (mem_closedBall_self D.pos.le) ha] with z hz _
    exact ⟨hz,by rw [D.ratio_one A j hz,hm,localSection,zpow_zero,one_mul]⟩
  obtain ⟨a,ha⟩ := B.point.surjective ⟨w,hw⟩
  let r := (B.point a).val
  have he : w = r := (congrArg Subtype.val ha).symm
  have hx : D.point 0 = places B a := D.center_eq (B.localExpression a).toParameter he
  obtain ⟨u,hu,hn,hf⟩ := D.signed_value (B.localExpression a) hx
  have hm : atPoint B (D.point 0) = indices B a := by
    unfold atPoint
    rw [Finset.sum_eq_single a,ite_eq_left hx]
    · intro b _ hb
      exact ite_eq_right fun h => hb (places_injective B (h.symm.trans hx))
    simp
  refine ⟨r,u,hi r (he.symm ▸ (A r).originalOpen_mem),hu,hn,?_⟩
  filter_upwards [hf] with z hz hz'
  obtain ⟨ht,hh⟩ := hz hz'
  exact ⟨ht.trans ((D.point z).preimage_mono inf_le_right),by rw [hm]; exact hh⟩

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
