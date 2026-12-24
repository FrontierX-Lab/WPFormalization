import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedPantsRetwist

/-! The common evaluated group of an actual physical pants retwist is a
continuous family of representations of its original cofinite reference,
with literal geometric marking at every full real parameter. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut GraphSeam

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
/-- The original same-type marked twist family directly in the native
representation space. The physical deformation uses the exact original word
evaluation and actual image subgroups. -/
theorem exists_marked_representation_chamber_retwist_family
    (hRoot : q root = 1)
    (s : X) (R : CofiniteSurfaceGroup) (hR : Deck R.val = generated J[s]) :
    ∃ hol : X → Representation R, Continuous hol ∧
      (∀ a : Deck R.val, (hol s).hom a = a.val) ∧
      ∀ t : X, Function.Injective (hol t).hom ∧ (hol t).hom.range = generated J[t] ∧
        HasGeometricMarking R (hol t) := by
  let j : Deck R.val ≃* generated J[s] := MulEquiv.subgroupCongr hR
  let a := j.trans E[s].symm
  let m : Deck R.val →* C(Fin r → ℝ,PSL2) :=
    (generated (F.continuousRetwistAlgebra q)).subtype.comp a.toMonoidHom
  let hol (t : X) : Representation R := ⟨(continuousRetwistEvaluation t).comp m⟩
  have hHol (t : X) (b : Deck R.val) :
      (hol t).hom b = (E[t] (a b)).val :=
    (F.continuousRetwistGeneratedEquiv_apply q root hPaths t (a b)).symm
  have hBased (b : Deck R.val) : (hol s).hom b = b.val := by
    rw [hHol]
    change (E[s] (E[s].symm (j b))).val = b.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨hol,continuous_induced_rng.mpr (continuous_pi fun b => (m b).continuous),hBased,?_⟩
  intro t
  let k := a.trans E[t]
  have hK (b : Deck R.val) : (hol t).hom b = (k b).val := hHol t b
  refine ⟨fun b c h => k.injective (Subtype.ext ((hK b).symm.trans (h.trans (hK c)))),?_,?_⟩
  · ext d
    constructor
    · rintro ⟨b,rfl⟩
      rw [hK]
      exact (k b).property
    · intro hd
      obtain ⟨b,hb⟩ := k.surjective ⟨d,hd⟩
      exact ⟨b,(hK b).trans (congrArg Subtype.val hb)⟩
  · obtain ⟨H,hI,hE⟩ := F.actual_prescribed_chamber_retwist_marking q root hPaths hRoot s t
    refine ⟨H,hI,fun b z => ?_⟩
    exact (hE (j b) z).trans (congrArg (fun g : PSL2 => g • H z) (hK b).symm)

include hPaths in
theorem exists_marked_representation_pants_retwist_family
    (hRoot : q root = 1)
    (_hGenus : ∀ c, D.genus c = 0) (_hEnds : ∀ c, D.boundaryCount c = 3)
    (s : X) (R : CofiniteSurfaceGroup) (hR : Deck R.val = generated J[s]) :
    ∃ hol : X → Representation R, Continuous hol ∧
      (∀ a : Deck R.val, (hol s).hom a = a.val) ∧
      ∀ t : X, Function.Injective (hol t).hom ∧ (hol t).hom.range = generated J[t] ∧
        HasGeometricMarking R (hol t) :=
  F.exists_marked_representation_chamber_retwist_family q root hPaths hRoot s R hR

#print axioms exists_marked_representation_chamber_retwist_family
#print axioms exists_marked_representation_pants_retwist_family

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
