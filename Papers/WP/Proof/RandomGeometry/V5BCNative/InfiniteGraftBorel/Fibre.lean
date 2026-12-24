import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.Actual
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Group

/-! Literal fibres of the EXISTING InfiniteStarSeed sigma algebra. The
pi/2 spine cast forgets only its initial-type proof, never its trajectory law. -/
noncomputable section
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Set Common VertexRoot RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local

abbrev Fibre (p : PatchShape) :=
  (Coordinates p.shape × PatchRootMark p) ×
    (Σ I : BlackPort p,OtherChildren p I × Spine (Real.pi/2))

def fibreGraft (p : PatchShape) (d : Fibre p) : GraftedData := infiniteGraftedData ⟨p,d⟩

def childOn (p : PatchShape) (j : BlackPort p)
    (d : Σ I : BlackPort p,OtherChildren p I × Spine (Real.pi/2)) : Code := by
  classical
  exact if h : j=d.1 then infiniteChildCode d.2.2 else finiteChildCode (d.2.1 ⟨j,h⟩)

theorem fibreGraft_children (p : PatchShape) (d : Fibre p) (j : BlackPort p) :
    (fibreGraft p d).children j=childOn p j d.2 := rfl

@[fun_prop] theorem measurable_halfSpineGeometry : Measurable halfSpineGeometry :=
  measurable_subtype_coe.subtype_mk

@[fun_prop] theorem measurable_infiniteChildCode : Measurable infiniteChildCode :=
  measurable_inr.comp measurable_halfSpineGeometry

@[fun_prop] theorem measurable_childOn (p : PatchShape) (j : BlackPort p) : Measurable (childOn p j) := by
  classical
  apply WP.V5.BC.measurable_sigma_sections
  intro I
  change Measurable (fun q : OtherChildren p I × Spine (Real.pi/2) =>
    if h : j=I then infiniteChildCode q.2 else finiteChildCode (q.1 ⟨j,h⟩))
  by_cases h : j=I
  · simp only [dite_eq_left h]
    exact measurable_infiniteChildCode.comp measurable_snd
  · simp only [dite_eq_right h]
    exact measurable_inl.comp ((measurable_pi_apply (⟨j,h⟩ : OtherPort p I)).comp measurable_fst)

@[fun_prop] theorem measurable_fibreChild (p : PatchShape) (j : BlackPort p) :
    Measurable (fun d : Fibre p => (fibreGraft p d).children j) := by
  simp_rw [fibreGraft_children]
  exact (measurable_childOn p j).comp measurable_snd

@[fun_prop] theorem measurable_fibrePatchCode (p : PatchShape) :
    Measurable (fun d : Fibre p => VertexRoot.patchCode (fibreGraft p d)) :=
  measurable_inl.comp ((WP.V5.BC.measurable_sigma_inclusion p.shape).comp measurable_fst.fst)

@[fun_prop] theorem measurable_markIndex (p : PatchShape) :
    Measurable (fun m : PatchRootMark p => m.1) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  change Measurable (fun _ : Fin (interiorDegree p i) × Triangle => i)
  exact measurable_const

@[fun_prop] theorem measurable_markPoint (p : PatchShape) :
    Measurable (fun m : PatchRootMark p => m.2.2.val) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact measurable_subtype_coe.comp measurable_snd

end WP.V5.Brownian.BC.InfiniteGraftBorel
