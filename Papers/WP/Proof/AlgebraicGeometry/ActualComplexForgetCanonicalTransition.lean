import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalRead

/-! Actual canonical chart transitions and detection of the zero morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


namespace Omega

open Opposite WP.Geometry.ModuleHomSheaf.UnitPullback

variable {X T S : Scheme.{0}} [X.IsSeparated] {q : X ⟶ k}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) (r : X)
    (t : T ⟶ X)

local notation "K" => actualCanonicalModuleAtlasLine A
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
local notation "O" => ActualRelativeCanonicalModuleFrame.originalOpen (A r)

theorem eval_top (h : ⊤ ≤ t ⁻¹ᵁ O) (a : (P t).obj (K) ⟶ unit T)
    {V : X.Opens} (hV : V ≤ O) (hT : ⊤ ≤ t ⁻¹ᵁ V) (x : Γ((K),V)) :
    T.presheaf.map (homOfLE hT).op (((J t).homEquiv _ _ a).app V x) =
      t.appLE V ⊤ hT (actualCanonicalModuleAtlasLine_sectionFrame A hV x) *
        read A r t h a := by
  rw [evaluated A r t h a hV x,map_mul,← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (f := T.presheaf.map _),← Functor.map_comp]
  change _ * T.presheaf.map (𝟙 (op (⊤ : T.Opens))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem transition (s : X) (h : ⊤ ≤ t ⁻¹ᵁ O) (hs : ⊤ ≤ t ⁻¹ᵁ (A s).originalOpen)
    (a : (P t).obj (K) ⟶ unit T) (l : ⊤ ≤ t ⁻¹ᵁ ((O) ⊓ (A s).originalOpen)) :
    read A s t hs a = t.appLE _ ⊤ l (SignedDegree.coefficient A inf_le_left inf_le_right) *
      read A r t h a := by
  let V := (O) ⊓ (A s).originalOpen
  let E := actualCanonicalModuleAtlasLine_sectionFrame A
    (show V ≤ (A s).originalOpen from inf_le_right)
  have hu := eval_top A s t hs a inf_le_right l (E.symm 1)
  rw [show actualCanonicalModuleAtlasLine_sectionFrame A inf_le_right (E.symm 1) = 1 from
    E.apply_symm_apply _,map_one (t.appLE _ ⊤ l).hom,one_mul] at hu
  exact hu.symm.trans (eval_top A r t h a inf_le_left l (E.symm 1))

theorem read_zero (h : ⊤ ≤ t ⁻¹ᵁ O) (a : (P t).obj (K) ⟶ unit T) :
    read A r t h a = 0 ↔ a = 0 := by
  have hinj : Function.Injective (unitCoefficient (C := T)) := by
    intro a b h
    ext U r
    rw [unitMapValue,unitMapValue,h]
  have hz : unitCoefficient (0 : unit T ⟶ unit T) = 0 := rfl
  rw [read,← hz,hinj.eq_iff,← cancel_epi (frame A r t h).inv,comp_zero]

theorem read_iso (h : ⊤ ≤ t ⁻¹ᵁ O) (a : (P t).obj (K) ⟶ unit T) [IsIso a] :
    IsUnit (read A r t h a) :=
  (Derivative.unit_iff _).mpr inferInstance

end Omega

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
