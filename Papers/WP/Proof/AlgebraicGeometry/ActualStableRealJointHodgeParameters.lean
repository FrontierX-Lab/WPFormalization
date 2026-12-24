import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranches

/-! Enter the Hodge patches from the analytic coordinates of the joint integration atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open StableReal ComplexEtale

local notation "st" => Newton.stable

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}

namespace Patch

variable {i : Charts st} {f : V → Point (families st i).base}

abbrev atBase (i : Charts st) (f : V → Point (families st i).base) (u : V) :=
  f u (IsLocalRing.closedPoint ℂ)

theorem lift_to_frame [CompleteSpace V] (i : Charts st)
    {f : V → Point (families st i).base} (h : AnalyticPoints f u) :
    let j := (Chart.patch i (atBase i f u)).inc
    ∃ b : V → Point (Spec (Chart.patch i (atBase i f u)).ring),
      AnalyticPoints b u ∧ ∀ᶠ t in 𝓝 u, b t ≫ j = f t := by
  let j := (Chart.patch i (atBase i f u)).inc
  have he : Set.range (f u) ⊆ Set.range j := by
    rintro _ ⟨v,rfl⟩
    rw [Subsingleton.elim v (IsLocalRing.closedPoint ℂ)]
    exact Chart.covered (atBase i f u)
  obtain ⟨b,hb⟩ := affine_lift j h (IsOpenImmersion.lift_fac j (f u) he)
  exact ⟨b,hb.analytic,hb.projects⟩

def ofFamily [CompleteSpace V] (i : Charts st)
    {f : V → Point (families st i).base} (h : AnalyticPoints f u) : Patch u :=
  ⟨i,atBase i f u,(lift_to_frame i h).choose,(lift_to_frame i h).choose_spec.1⟩

theorem ofFamily_projects [CompleteSpace V] (i : Charts st)
    {f : V → Point (families st i).base} (h : AnalyticPoints f u) :
    ∀ᶠ t in 𝓝 u, (ofFamily i h).param t ≫ (Chart.patch i (atBase i f u)).inc = f t :=
  (lift_to_frame i h).choose_spec.2

end Patch

namespace Atlas

local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st

variable (i : Index (families st))

def base (t : Model d) : Point (families st i.1).base :=
  (P i).coordinates.point t ≫ (P i).j

theorem regular {t : Model d} (h : t ∈ (P i).coordinates.domain) :
    AnalyticPoints (base i) t :=
  ((P i).coordinates.analytic t h).comp (P i).j

def patch {t : Model d} (h : t ∈ (P i).coordinates.domain) : Patch t :=
  Patch.ofFamily i.1 (regular i h)

theorem patch_projects {t : Model d} (h : t ∈ (P i).coordinates.domain) :
    ∀ᶠ w in 𝓝 t, (patch i h).param w ≫ (Chart.patch i.1 (Patch.atBase i.1 (base i) t)).inc =
      base i w :=
  Patch.ofFamily_projects i.1 (regular i h)

end Atlas

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
