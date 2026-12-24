import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRegularOpen

/-! Limit and separation for the relative line over an arbitrary affine coefficient chart. -/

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

variable {R : Type} [CommRing R]

abbrev line (R : Type) [CommRing R] := Spec (CommRingCat.of (MvPolynomial (Fin 1) R))

abbrev foot (R : Type) [CommRing R] : line R ⟶ Spec (CommRingCat.of R) :=
  sp MvPolynomial.C

def coordinate (w : Point (line R)) : ℂ := pull w (MvPolynomial.X 0)

def graph (t : Point (Spec (CommRingCat.of R))) (a : ℂ) : Point (line R) :=
  sp (MvPolynomial.eval₂Hom (pull t) (fun _ => a))

theorem graph_foot (t : Point (Spec (CommRingCat.of R))) (a : ℂ) : graph t a ≫ foot R = t := by
  apply Spec.preimage_injective
  rw [Spec.preimage_comp,graph,foot,sp,sp,Spec.preimage_map,Spec.preimage_map]
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _

theorem graph_value (t : Point (Spec (CommRingCat.of R))) (a : ℂ) :
    coordinate (graph t a) = a := by
  rw [coordinate,graph,pull,sp,Spec.preimage_map]
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem graph_center (w : Point (line R)) : graph (w ≫ foot R) (coordinate w) = w := by
  apply Spec.preimage_injective
  rw [graph,sp,Spec.preimage_map]
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [CommRingCat.hom_ofHom,MvPolynomial.eval₂Hom_C,pull,Spec.preimage_comp,foot,sp,
      Spec.preimage_map]
    rfl
  intro i
  rw [CommRingCat.hom_ofHom,MvPolynomial.eval₂Hom_X',Subsingleton.elim i 0]
  rfl

theorem graph_limit {I : Type} {L : Filter I} {f : I → Point (Spec (CommRingCat.of R))}
    {u : Point (Spec (CommRingCat.of R))} {a : I → ℂ} {x : ℂ}
    (hu : PointLimit f L u) (ha : Tendsto a L (𝓝 x)) :
    PointLimit (fun i => graph (f i) (a i)) L (graph u x) := by
  apply point_limit_of_values
  intro r
  simp only [graph,pull,sp,Spec.preimage_map,CommRingCat.hom_ofHom]
  induction r using MvPolynomial.induction_on with
  | C b =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact value_tendsto hu b
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact hp.mul ha

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
