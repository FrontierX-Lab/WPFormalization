import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyIrreducible

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

theorem geometric_stable (A : PointedPrestableFamily k₀ g n)
    [SmoothOfRelativeDimension 1 A.projection] (hr : 2 < 2 * g + n) (hn : 0 < n) :
    HasFiniteGeometricAutomorphisms A := by
  intro K _ _ y
  let q := pullback.snd A.projection y
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (pullback A.projection y) := actualPointedPrestableGeometricFibre_isReduced A y
  let _ : IsNoetherian (pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian A y
  let _ := geometric_irreducible A K y
  let T := A.geometricFibres K y
  let _ : IsProper q := T.proper
  let v := fibreMarks A y
  have hv : Function.Injective v := by
    intro i j he
    by_contra hne
    let G := cartesianPrestableFamily A y
    let z := IsLocalRing.closedPoint K
    have hij : G.marks i = G.marks j := he
    exact (Set.disjoint_left.mp (G.disjoint hne)) (a := G.marks i z)
      (Set.mem_range_self _) ⟨z, by rw [hij]⟩
  have step {m : ℕ} (w : Fin m → Fin n) (h : Finite (MarkedFamilyIso q q (v ∘ w) (v ∘ w))) :
      Finite (MarkedFamilyIso q q v v) := by
    let r : MarkedFamilyIso q q v v → MarkedFamilyIso q q (v ∘ w) (v ∘ w) := fun b =>
      ⟨b.iso,b.hom_over,fun i => b.marks (w i)⟩
    exact Finite.of_injective r (fun _ _ e =>
      MarkedFamilyIso.ext_iso
        (congrArg (fun a : MarkedFamilyIso q q (v ∘ w) (v ∘ w) => a.iso) e))
  by_cases gh : g = 0
  · let w : Fin 3 ↪ Fin n := Fin.castLEEmb (by omega)
    exact step w (finite_actualIrreducibleThreeMarkedAutomorphisms q T.nodal T.dimension.le
      (v ∘ w) (fun i => actualPointedPrestableGeometricFibre_section A y (w i))
      (hv.comp w.injective))
  let w := fun _ : Fin 1 => (⟨0,hn⟩ : Fin n)
  have hs : SmoothOfRelativeDimension 1 q := MorphismProperty.pullback_snd _ _
    (inferInstanceAs (SmoothOfRelativeDimension 1 A.projection))
  have hg : Module.finrank K (nativeStructureCohomology q 1) = g := T.genus
  exact step w (finite_actualIrreducibleOneMarkedAutomorphisms q T.nodal T.dimension.le
    (v ∘ w) (fun i => actualPointedPrestableGeometricFibre_section A y (w i))
    ⟨_,𝟙 _,inferInstance,_,rfl,by rw [Category.id_comp]; exact hs⟩ (by omega))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
