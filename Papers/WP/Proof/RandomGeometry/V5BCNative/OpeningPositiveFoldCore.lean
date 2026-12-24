import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldLift
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup

/-! The literal opened fold group has its own finite-area regular
convex core. Only the previously registered ordinary finite-generation
core theorem is used for geometry of its ends. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Classical IsMulCommutative

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FiniteCutPantsModel

theorem openingFoldSurfaceGroup_fg {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) : (openingFoldSurfaceGroup R.geometry.atlas d hd).val.group.FG := by
  let := R.verticesFinite
  let : Finite (OpeningFoldIndex t) := Finite.of_injective Subtype.val Subtype.val_injective
  change (openingFoldHom R.geometry.atlas d).range.FG
  exact (Group.fg_iff_subgroup_fg _).mp inferInstance

theorem openingFoldSurfaceGroup_noncyclic {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) : ¬IsCyclic (openingFoldSurfaceGroup R.geometry.atlas d hd).val.group := by
  intro hc
  let : IsCyclic (openingFoldHom R.geometry.atlas d).range := hc
  let E := MonoidHom.ofInjective (openingFoldHom_injective R.geometry.atlas hd)
  let : IsCyclic (FreeGroup (OpeningFoldIndex t)) := isCyclic_of_injective E.toMonoidHom E.injective
  let a := R.leafLabels 0
  let b := R.leafLabels (⟨1,by have := t.1.numLeaves_pos; omega⟩ : Fin (t.1.numLeaves+1))
  have hab : b ≠ a := by
    intro h
    have he := congrArg Fin.val (R.leafLabels.injective h)
    change 1 = 0 at he
    omega
  let q : FreeGroup (OpeningFoldIndex t) →* FreeGroup Bool :=
    FreeGroup.lift (fun v => FreeGroup.of (decide (v = a)))
  have h := congrArg q (mul_comm (FreeGroup.of a) (FreeGroup.of b))
  exact WP.V5.Spectral.FunnelPingPongProof.free_bool_generators_not_commute
    (by simpa [q,map_mul,hab] using h)

/-- The actual positive convex core has nonempty interior and finite
area, with locally geodesic frontier and compact projected boundary.
The classical input is the exact already registered ordinary theorem
for finitely generated noncyclic Fuchsian groups. -/
theorem actual_opening_fold_finite_regular_core {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
    let l := openingFoldCoherentLift R.geometry.atlas d hd
    let _ := native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ := lift_discrete (Deck Γ) l
    let _ := lift_free (Deck Γ) l
    let K := CoreCover.coreDomain Γ.val.group
    (interior K).Nonempty ∧ ConvexDomain.LocallyGeodesicBoundary K ∧ convexCoreArea Γ ≠ ⊤ ∧
      IsCompact (OrbitSurface.projection l.group '' frontier K) := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
  let l := openingFoldCoherentLift R.geometry.atlas d hd
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let := lift_discrete (Deck Γ) l
  let := lift_free (Deck Γ) l
  have h := WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry
    (Deck Γ) l (openingFoldSurfaceGroup_fg R d hd) (openingFoldSurfaceGroup_noncyclic R d hd)
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  rw [lifted_core_area_eq Γ l]
  exact h.2.2.1

end WP.V5.Brownian.BC.OpeningHead
