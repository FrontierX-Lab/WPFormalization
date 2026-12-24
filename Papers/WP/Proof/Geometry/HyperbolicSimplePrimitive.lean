import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Topology.Annulus.PrimitiveTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots Axial.CyclicCoordinates

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The class of the literal original projected closed loop has exactly the
actual endpoint monodromy, with Mathlib's opposite-group convention. -/
theorem basedClass_projectedLoop (F : C(unitInterval, ℍ)) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    Loops.fundamentalGroupEquiv Γ (F 0)
      (basedClass (SubgroupLoops.projectedLoop Γ F γ hγ)) = MulOpposite.op γ := by
  let p : Path (F 0) (γ • F 0) := ⟨F, rfl, hγ⟩
  exact Loops.fundamentalGroupEquiv_projectedLoop Γ γ p

/-- A simple loop with a hyperbolic actual lift endpoint is primitive in the
original deck subgroup. The proof uses the constructed actual cyclic cover,
its punctured-plane homeomorphism, and the proved planar primitive theorem. -/
theorem primitive_of_simple_hyperbolic_lift (f : ClosedLoop (OrbitSurface Γ))
    (hsimple : f.Simple) (F : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hhyper : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ := by
  obtain ⟨δ, m, hm, hprimitive, hδ, hroot, _⟩ := exists_primitive_root Γ γ hhyper
  let K : Subgroup SL(2, ℝ) := Subgroup.zpowers (δ : SL(2, ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr δ.property
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  let d : K := ⟨δ, Subgroup.mem_zpowers _⟩
  let k : K := d ^ m
  have hk : (k : SL(2, ℝ)) = (γ : SL(2, ℝ)) :=
    congrArg (fun g : Γ => (g : SL(2, ℝ))) hroot.symm
  have hend : F 1 = (k : SL(2, ℝ)) • F 0 := by rw [hk]; exact hγ
  let g := SubgroupLoops.projectedLoop K F k hend
  have hgsimple : g.Simple :=
    SubgroupLoops.projectedLoop_simple K Γ hK f hsimple F hF k hend
  have hmono : Loops.fundamentalGroupEquiv K (F 0) (basedClass g) = MulOpposite.op k :=
    basedClass_projectedLoop K F k hend
  have hgessential : basedClass g ≠ 1 := by
    intro he
    have hkone : k = 1 := by
      have hop : MulOpposite.op k = 1 := hmono.symm.trans
        ((congrArg (Loops.fundamentalGroupEquiv K (F 0)) he).trans
          (Loops.fundamentalGroupEquiv K (F 0)).map_one)
      exact congrArg MulOpposite.unop hop
    have hfixed : (γ : SL(2, ℝ)) • F 0 = F 0 := by
      rw [← hk, hkone]
      exact one_smul _ _
    exact (hyperbolic_smul_ne γ hhyper (F 0)) hfixed
  have hnotproper := simple_essential_primitive_of_homeomorph
    (quotientPuncture δ hδ) g hgsimple hgessential
  have hmone : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    let c := (Loops.fundamentalGroupEquiv K (F 0)).symm (MulOpposite.op d)
    have hc : c ^ m = basedClass g := by
      apply (Loops.fundamentalGroupEquiv K (F 0)).injective
      rw [map_pow, MulEquiv.apply_symm_apply, hmono]
      exact (MulOpposite.op_pow d m).symm
    exact hnotproper c m hm2 hc
  have heq : γ = δ := by simpa only [hmone, pow_one] using hroot
  simpa only [heq] using hprimitive

/-- The original simple positive-homotopy-length conditions alone now imply
primitive actual deck endpoint for every genuine lift. -/
theorem primitive_of_simple_positiveHomotopyLength (f : ClosedLoop (OrbitSurface Γ))
    (hsimple : f.Simple) (hpositive : f.PositiveHomotopyLength)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ :=
  primitive_of_simple_hyperbolic_lift Γ f hsimple F hF γ hγ
    (hyperbolic_of_positiveHomotopyLength Γ f hpositive F (funext hF) γ hγ)

end WP.Geometry.HyperbolicModel.FreeLoops
