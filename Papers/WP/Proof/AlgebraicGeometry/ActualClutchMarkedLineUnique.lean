import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! The two smooth marked points determine the closed exceptional line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

theorem marked_line_iso_unique [IsAlgClosed K] [CharZero K]
    (G : StableMarkedCurveFamily (pt K) g (n + 1)) [IsReduced G.prestable.curve]
    [IsNoetherian G.prestable.curve] (hD : topologicalKrullDim G.prestable.curve = 1)
    (t : Fin n) (j j' : L ⟶ G.prestable.curve) [IsClosedImmersion j] [IsClosedImmersion j']
    (u v u' v' : pt K ⟶ L)
    (hu : u ≫ j = G.prestable.marks 0) (hv : v ≫ j = G.prestable.marks t.succ)
    (hu' : u' ≫ j' = G.prestable.marks 0) (hv' : v' ≫ j' = G.prestable.marks t.succ) :
    ∃! e : L ≅ L, e.hom ≫ j' = j := by
  let _ : IsReduced L := ProjectiveLineGeometry.projectiveLine_reduced K
  let k := IsLocalRing.closedPoint K
  let Z : IrreducibleComponent G.prestable.curve :=
    ⟨_,line_component j hD (line_mark_nondegenerate G j t u v hu hv k)⟩
  let W : IrreducibleComponent G.prestable.curve :=
    ⟨_,line_component j' hD (line_mark_nondegenerate G j' t u' v' hu' hv' k)⟩
  let _ := G.prestable.proper
  let _ : Finite (IrreducibleComponent G.prestable.curve) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have hz : G.prestable.marks 0 k ∈ Z.val :=
    ⟨u k,congrArg (fun f : pt K ⟶ G.prestable.curve => f k) hu⟩
  have hw : G.prestable.marks 0 k ∈ W.val :=
    ⟨u' k,congrArg (fun f : pt K ⟶ G.prestable.curve => f k) hu'⟩
  have hs := (actualStableFieldMark_lift_on_normalizedComponent G 0 Z hz).2
  have ha := smooth_single_component G.prestable.projection Z _ hz hs
  have he : W = Z := by
    by_contra e
    exact (mem_actualSingleComponentOpen_iff Z _).mp ha W e hw
  obtain ⟨e,he⟩ := reducedClosedImmersion_exists_iso_of_range_eq j j'
    (congrArg Subtype.val he.symm)
  refine ⟨e,he,?_⟩
  intro d hd
  apply Iso.ext
  exact (cancel_mono j').mp (hd.trans he.symm)

theorem marked_line_iso_unique_fibre [IsAlgClosed K] [CharZero K]
    (A : StableMarkedCurveFamily S g (n + 1)) (x : pt K ⟶ S) (t : Fin n) :
    let G := cartesianStableFamily A x
    ∀ (j j' : L ⟶ G.prestable.curve) [IsClosedImmersion j] [IsClosedImmersion j']
      (u v u' v' : pt K ⟶ L),
      u ≫ j = G.prestable.marks 0 → v ≫ j = G.prestable.marks t.succ →
      u' ≫ j' = G.prestable.marks 0 → v' ≫ j' = G.prestable.marks t.succ →
      ∃! e : L ≅ L, e.hom ≫ j' = j := by
  intro G j j' hj hj' u v u' v' hu hv hu' hv'
  let _ : IsReduced G.prestable.curve := actualPointedPrestableGeometricFibre_isReduced
    A.prestable x
  let _ : IsNoetherian G.prestable.curve := actualPointedPrestableGeometricFibre_isNoetherian
    A.prestable x
  exact marked_line_iso_unique G (A.prestable.geometricFibres K x).dimension
    t j j' u v u' v' hu hv hu' hv'

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
