import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionChart
import Papers.WP.Proof.AlgebraicGeometry.ActualContractedComponentUnstable

/-! A finite flat pencil separating any prescribed finite set of closed curve points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open TopologicalSpace IsLocalRing
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections StableBranchCover

variable {K : Type} [Field K] {X : Scheme.{0}} {g n : ℕ}
local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

variable [IsAlgClosed K] [IsReduced X]

set_option maxHeartbeats 1300000 in
-- Track the valuations of each prescribed coordinate on the actual nodal curve.
theorem separating_pencil (q : X ⟶ k) (F : PrestableFieldFibre q g) (S : Set X)
    (hS : S.Finite) (hz : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ E : X ⟶ L, E ≫ π = q ∧ IsFinite E ∧ Flat E ∧ Set.InjOn E S := by
  classical
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  have hc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hS.isClosed_biUnion hz
  let G : X.Opens := ⟨Sᶜ, hc.isOpen_compl⟩
  have hg (Z) (hZ : Z ∈ irreducibleComponents X) : hZ.1.genericPoint ∈ G := by
    intro h
    exact actualNodalGenericPoints_avoid_closed q F.nodal _ (hz _ h)
      (genericPoints.ofComponent ⟨Z, hZ⟩) rfl
  let J := {x : X // x ∉ G}
  let : Finite J := (actualNodalCurve_outsideGenericOpen_finite q F.nodal G hg).to_subtype
  let : Fintype J := Fintype.ofFinite J
  let w : J ↪ K := (Fintype.equivFin J).toEmbedding.trans
    ((Fin.valEmbedding).trans (Infinite.natEmbedding K))
  obtain ⟨V, hV, hJ, ε, hKer, hJets⟩ :=
    exists_actualNodalFiniteFlatProjection_allJetsOutsideGenericOpen q F G hg
  let _ := actualOpenGroundAlgebra q V
  obtain ⟨E, β, hπ, hfin, hfl, _, he, hb⟩ := hJets (fun _ => 1)
    (fun i => algebraMap K Γ(X, V) (w i))
  have hm (i : J) : β - algebraMap K Γ(X, V) (w i) ∈ RingHom.ker (ε i).toRingHom := by
    simpa only [pow_one] using hb i
  have heq (i j : J) (hij : E i.val = E j.val) : i = j := by
    have h₀ := hm i
    rw [hKer i] at h₀
    have h₁ := projection_value q hV β E he ⟨i.val, hJ i⟩ ⟨j.val, hJ j⟩ hij (w i) h₀
    rw [← hKer j] at h₁
    have h₂ := hm j
    change ε j (β - algebraMap K Γ(X, V) (w i)) = 0 at h₁
    change ε j (β - algebraMap K Γ(X, V) (w j)) = 0 at h₂
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h₁ h₂
    exact w.injective (h₁.symm.trans h₂)
  refine ⟨E, hπ, hfin, hfl, ?_⟩
  intro x hx y hy h
  exact congrArg Subtype.val (heq ⟨x, fun e => e hx⟩ ⟨y, fun e => e hy⟩ h)


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
