import Papers.WP.Proof.AlgebraicGeometry.ActualClutchChartDrop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseSpace

/-! Attach a fixed elliptic curve at the final retained marking on the same chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S : Scheme.{0}} {g n : ℕ}

def fixed (s : S ⟶ pt ℂ) : StableMarkedCurveFamily S 1 1 :=
  cartesianStableFamily
    (complexStableOnePointOfCoefficients ⟨(1,0),Or.inl one_ne_zero⟩) s

structure Tail (A : M g (n + 1)) where
  family : StableMarkedCurveFamily A.base (g + 1) n
  i : A.family.prestable.curve ⟶ family.prestable.curve
  j : (fixed A.ground).prestable.curve ⟶ family.prestable.curve
  first : IsClosedImmersion i
  second : IsClosedImmersion j
  hi : i ≫ family.prestable.projection = A.family.prestable.projection
  hj : j ≫ family.prestable.projection = (fixed A.ground).prestable.projection
  meet : IsPullback (A.family.prestable.marks (Fin.last n))
    ((fixed A.ground).prestable.marks 0) i j
  cover : Set.range i ∪ Set.range j = Set.univ
  marks : ∀ t : Fin n, family.prestable.marks t = A.family.prestable.marks t.castSucc ≫ i

attribute [instance] Tail.first Tail.second

def Tail.obj {A : M g (n + 1)} (T : Tail A) : M (g + 1) n :=
  ⟨A.base,A.noetherian,A.ground,T.family⟩

theorem exists_tail (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] :
    Nonempty (Tail A) := by
  let _ : IsNoetherian A.base := ⟨⟩
  let _ : Finite (irreducibleComponents A.base) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨D,i,j,hi,hj,hm,_,_,hs,hc,_⟩ :=
    SepTree.Attach.stable_chart_join A.family (fixed A.ground)
  refine ⟨⟨D,i,j,inferInstance,inferInstance,hi,hj,hs,hc,?_⟩⟩
  intro t
  rw [hm]
  exact Fin.addCases_left t

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
