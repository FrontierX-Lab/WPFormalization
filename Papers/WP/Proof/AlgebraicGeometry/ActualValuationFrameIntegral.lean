import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPointCoefficient

/-! Integrality of a logarithmic transition function follows from the
unit differential on the genuine Gauss source chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open KaehlerDifferential

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic

local notation "A" => actualValuationCanonicalFrame
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "M" => actualStableCanonicalModuleLine_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
  {G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n}
  {x : G.prestable.curve} (C : ActualStableGaussCentre K G x)

private abbrev OU {X : Scheme.{0}} (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

private theorem solve {B L : Type} [CommRing B] [Field L] [Algebra B L]
    (z w u : B) (v a : L) (hu : IsUnit u)
    (h : algebraMap B L u = algebraMap B L z * v)
    (h' : algebraMap B L w = a * v) : a ∈ (algebraMap B L).range := by
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  refine ⟨w * z * d,?_⟩
  have h1 := congrArg (algebraMap B L) hd
  rw [map_mul,h,map_one] at h1
  rw [map_mul,map_mul,h']
  calc
    _ = a * (algebraMap B L z * v * algebraMap B L d) := by ring
    _ = _ := by rw [h1,mul_one]

set_option maxHeartbeats 2400000 in
-- Test on a genuine original affine coordinate with unit derivative in the source valuation ring.
omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
/-- A comparison already integral in the target differential frame gives
an integral transition coefficient in the pulled source and target frames. -/
theorem frame_integral {N : (Spec (CommRingCat.of C.L)).Modules}
    (f : Spec (CommRingCat.of C.L) ⟶ G.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (line G) ≅ N)
    (hf : Spec.algebraMap C.B C.L ≫ C.b = f)
    {ι : Type} (O : ι → G.prestable.curve.Opens)
    (E : ∀ i, (line G).over (O i) ≅ OU (O i)) (hO : iSup O = ⊤)
    (i : ι) (hi : x ∈ O i) (h : ⊤ ≤ f ⁻¹ᵁ O i)
    {P : (Spec (CommRingCat.of C.L)).Opens} (J : N.over P ≅ OU P) (hj : ⊤ ≤ P)
    (z : C.B) (hz : Identifies (generic C) (readout J hj) (algebraMap C.B C.L z) G f b) :
    let I := actualRankOneFrame_pullback O E f b hO i
    (Scheme.ΓSpecIso (CommRingCat.of C.L)).hom
      (actualOpenFrameSections I h ((actualOpenFrameSections J hj).symm 1)) ∈
      (algebraMap C.B C.L).range := by
  intro I
  obtain ⟨W,hW,hx,hk⟩ := exists_isAffineOpen_mem_and_subset
    (U := O i ⊓ (A G x).originalOpen) (x := x) ⟨hi,(A G x).originalOpen_mem⟩
  let U : G.prestable.curve.affineOpens := ⟨W,hW⟩
  let k : U.val ≤ O i := hk.trans inf_le_left
  let j : U.val ≤ (A G x).originalOpen := hk.trans inf_le_right
  have e : C.b ⁻¹ᵁ U.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem C.b
    (by rw [C.centre]; exact hx)
  have e' : f ⁻¹ᵁ U.val = ⊤ := by
    rw [← hf]
    change Spec.algebraMap C.B C.L ⁻¹ᵁ (C.b ⁻¹ᵁ U.val) = ⊤
    rw [e]
    rfl
  obtain ⟨r,hr⟩ := C.unitDerivative U e
  let a := differential G U j r
  let v := value (readout J hj) f b e' a
  let w := actualOpenFrameSections (E i) k a
  refine solve z (affineTargetSectionMap C.b e w) _ v _ hr ?_ ?_
  · have H := hz U j e' r
    rw [genericPoint_value G C C.b f hf U e e',generic_apply] at H
    exact H
  · refine (genericPoint_value G C C.b f hf U e e' w).symm.trans ?_
    refine (readout_pullback f b O E hO k e' h a).symm.trans ?_
    exact readout_pair I J h hj _

end WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
