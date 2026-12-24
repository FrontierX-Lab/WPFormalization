import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.ParabolicCylinder

/-! The ORIGINAL simple parabolic monodromy is primitive. The actual cyclic
cover is constructed and retains its original projection to the same surface. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.V5.Local.ConformalWitness.ParabolicLoops

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

/-- The existing actual parabolic quotient, followed by genuine polar
coordinates. Both signs of its nonzero real shift are retained. -/
def parabolicQuotientPuncture (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) (hq : q ≠ 0) :
    OrbitSurface (Subgroup.zpowers A) ≃ₜ {z : ℂ // z ≠ 0} :=
  (parabolicQuotientHomeomorph P A q hform).trans
    ((Homeomorph.prodComm (AddCircle q) ℝ).trans (cylinderPuncture q hq))

/-- Simplicity on the original surface, with its actual nonidentity parabolic
lift endpoint, forces exponent one in the real primitive-root theorem. -/
theorem primitive_of_simple_parabolic_lift (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2) :
    ∀ eta : Gamma, ∀ m : ℕ, 2 ≤ m → eta ^ m ≠ gamma := by
  obtain ⟨P, delta, q, m, hq, hm, hform, _, _, hprimitive, hroot, _⟩ :=
    exists_actual_parabolic_cusp_frame Gamma gamma hne hpar
  let K : Subgroup SL(2, ℝ) := Subgroup.zpowers (delta : SL(2, ℝ))
  have hK : K ≤ Gamma := Subgroup.zpowers_le.mpr delta.property
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Gamma hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Gamma hK
  let d : K := ⟨delta, Subgroup.mem_zpowers _⟩
  let k : K := d ^ m
  have hk : (k : SL(2, ℝ)) = (gamma : SL(2, ℝ)) :=
    congrArg (fun g : Gamma => (g : SL(2, ℝ))) hroot.symm
  have hendK : F 1 = (k : SL(2, ℝ)) • F 0 := by rw [hk]; exact hend
  let g := SubgroupLoops.projectedLoop K F k hendK
  have hgsimple : g.Simple :=
    SubgroupLoops.projectedLoop_simple K Gamma hK f hsimple F hF k hendK
  have hmono := FreeLoops.basedClass_projectedLoop K F k hendK
  have hgessential : basedClass g ≠ 1 := by
    intro he
    have hkone : k = 1 := by
      have hop : MulOpposite.op k = 1 := hmono.symm.trans
        ((congrArg (Loops.fundamentalGroupEquiv K (F 0)) he).trans
          (Loops.fundamentalGroupEquiv K (F 0)).map_one)
      exact congrArg MulOpposite.unop hop
    have hgone : gamma = 1 := by
      apply Subtype.ext
      calc
        (gamma : SL(2, ℝ)) = (k : SL(2, ℝ)) := hk.symm
        _ = 1 := congrArg (fun x : K => (x : SL(2, ℝ))) hkone
    exact hne hgone
  have hnotproper := simple_essential_primitive_of_homeomorph
    (parabolicQuotientPuncture P delta q hform hq) g hgsimple hgessential
  have hmone : m = 1 := by
    by_contra hmne
    have hm2 : 2 ≤ m := by omega
    let c := (Loops.fundamentalGroupEquiv K (F 0)).symm (MulOpposite.op d)
    have hc : c ^ m = basedClass g := by
      apply (Loops.fundamentalGroupEquiv K (F 0)).injective
      rw [map_pow, MulEquiv.apply_symm_apply, hmono]
      exact (MulOpposite.op_pow d m).symm
    exact hnotproper c m hm2 hc
  have hdelta : gamma = delta := by simpa only [hmone, pow_one] using hroot
  simpa only [hdelta] using hprimitive

end WP.V5.Local.ConformalWitness.ParabolicLoops
