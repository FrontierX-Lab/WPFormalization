import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedPantsRetwist
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFinitePeripheralSigns

/-! The common native pants marking also transports any actual principal
marked subgroup of the cofinite completion. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut GraphSeam
open WP.V5.CuspOpening

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ, PSL2))
  (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)

local notation "X" => (Fin r → ℝ)
local notation "J[" s "]" => ((F.physicalRetwist s).nativeAlgebra (fun c => q c s))
local notation "E[" s "]" => (F.continuousRetwistGeneratedEquiv q root hPaths s)

include hPaths in
/-- The physical retwist preserves the actual old marking on any fixed
subgroup, including the principal mixed source of a cofinite completion.
All relative words still evaluate as the very same continuous words. -/
theorem exists_relative_geometrically_marked_chamber_retwist
    (hRoot : q root = 1)
    (s : X) (R : CofiniteSurfaceGroup) (rho : Representation R)
    (hMark : HasGeometricMarking R rho) (hR : rho.hom.range ≤ generated J[s]) :
    ∃ hol : X → Representation R, Continuous hol ∧ hol s = rho ∧
      ∀ t : X, HasGeometricMarking R (hol t) ∧
        (Function.Injective rho.hom → Function.Injective (hol t).hom) ∧
        ∀ a : Deck R.val, (hol t).hom a =
          (F.continuousRetwistBetween q root hPaths s t ⟨rho.hom a,hR ⟨a,rfl⟩⟩).val := by
  let f := rho.hom.codRestrict (generated J[s]) fun b => hR ⟨b,rfl⟩
  let m : Deck R.val →* C(Fin r → ℝ,PSL2) :=
    ((generated (F.continuousRetwistAlgebra q)).subtype.comp E[s].symm.toMonoidHom).comp f
  let hol (t : X) : Representation R := ⟨(continuousRetwistEvaluation t).comp m⟩
  have hHol (t : X) (b : Deck R.val) :
      (hol t).hom b = (F.continuousRetwistBetween q root hPaths s t (f b)).val :=
    (F.continuousRetwistGeneratedEquiv_apply q root hPaths t (E[s].symm (f b))).symm
  have hBased : hol s = rho := by
    change Representation.mk _ = Representation.mk _
    congr 1
    ext b
    rw [hHol]
    change (E[s] (E[s].symm (f b))).val = rho.hom b
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨hol,continuous_induced_rng.mpr (continuous_pi fun b => (m b).continuous),hBased,?_⟩
  intro t
  let k := F.continuousRetwistBetween q root hPaths s t
  obtain ⟨U,hU,hUE⟩ := hMark
  obtain ⟨T,hT,hTE⟩ := F.actual_prescribed_chamber_retwist_marking q root hPaths hRoot s t
  refine ⟨⟨U.trans T,opening_isotopy_trans hU hT,fun b z => ?_⟩,fun hInj b c he => ?_,hHol t⟩
  · change T (U (b.val • z)) = (hol t).hom b • T (U z)
    rw [hUE,hHol]
    exact hTE (f b) (U z)
  · apply hInj
    exact congrArg (fun d : generated J[s] => d.val)
      (k.injective (Subtype.ext ((hHol t b).symm.trans (he.trans (hHol t c)))))

include hPaths in
theorem exists_relative_geometrically_marked_pants_retwist
    (hRoot : q root = 1)
    (_hGenus : ∀ c, D.genus c = 0) (_hEnds : ∀ c, D.boundaryCount c = 3)
    (s : X) (R : CofiniteSurfaceGroup) (rho : Representation R)
    (hMark : HasGeometricMarking R rho) (hR : rho.hom.range ≤ generated J[s]) :
    ∃ hol : X → Representation R, Continuous hol ∧ hol s = rho ∧
      ∀ t : X, HasGeometricMarking R (hol t) ∧
        (Function.Injective rho.hom → Function.Injective (hol t).hom) ∧
        ∀ a : Deck R.val, (hol t).hom a =
          (F.continuousRetwistBetween q root hPaths s t ⟨rho.hom a,hR ⟨a,rfl⟩⟩).val :=
  F.exists_relative_geometrically_marked_chamber_retwist q root hPaths hRoot s R rho hMark hR

#print axioms exists_relative_geometrically_marked_chamber_retwist
#print axioms exists_relative_geometrically_marked_pants_retwist

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
