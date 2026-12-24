import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOrbitHausdorff

/-! The forgetful projection gives a continuous map on the actual orbit spaces. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) (R : P.Pairs) {B : Q.Pairs}
    {N : ℕ} (U : P.FiniteCover N)

open Pieces.Moving.FibreIntegral.Relative

def projectObject (w : Q.Objects) : P.Objects :=
  ⟨F.onIndex w.1,F.onChart w.1 w.2.val,F.mapsChart _ w.2.property⟩

include R in
theorem projectObject_invariant (B : Q.Pairs) (u v : Q.Objects)
    (h : Q.orbitSetoid.r u v) :
    P.orbit (F.projectObject u) = P.orbit (F.projectObject v) := by
  obtain ⟨i,x,hx⟩ := u
  obtain ⟨j,y,hy⟩ := v
  obtain ⟨a,rfl,rfl,ha,rfl⟩ := (overlap_iff B hx hy).mp h
  obtain ⟨G⟩ := F.exists_germ R a x ha
  obtain ⟨b,_⟩ := exists_iso_of_point G.source G.target G.left G.right
  exact (P.orbit_eq _ _).mpr ⟨b⟩

def orbitMap (B : Q.Pairs) : Q.Orbits → P.Orbits :=
  Quotient.lift (P.orbit ∘ F.projectObject) (F.projectObject_invariant R B)

theorem orbitMap_continuous (B : Q.Pairs) : Continuous (F.orbitMap R B) := by
  apply continuous_quot_lift
  apply P.orbit_continuous.comp
  apply continuous_sigma_iff.mpr
  intro i
  have hf : ContinuousOn (F.onChart i) (Q i).coordinates.domain :=
    (F.analytic i).continuousOn
  have hσ : Continuous (fun z : ↥(P (F.onIndex i)).coordinates.domain =>
      (⟨F.onIndex i,z⟩ : P.Objects)) :=
    @continuous_sigmaMk (Index Y) (fun j : Index Y => ↥(P j).coordinates.domain) _ (F.onIndex i)
  exact hσ.comp (hf.domRestrict.subtype_mk fun z => F.mapsChart i z.property)

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
