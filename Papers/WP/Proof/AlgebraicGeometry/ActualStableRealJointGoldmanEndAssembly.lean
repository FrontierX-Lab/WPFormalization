import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndOrientation

/-! Genuine chambers supply the labelled relative polygons at a separating axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.Axial
open scoped Pointwise
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {n k : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {a : PSLAxis R.val} {c : CutComponent a} (C : SingleChamber P a c k)

local notation "K" => componentStabilizer a c
local notation "Y" i:max => SingleChamber.f C (PeripheralSystem.generator (SingleChamber.Q C) i)
local notation "b" => SingleChamber.j C

theorem SingleChamber.polygon (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (d : K) (hd : IsConj (Y b) d) (u v : List (Deck R.val))
    (he : u ++ v.map Inv.inv = [d.val]) :
    ∃ A : Goldman.Polygon (K) u v, (∀ i ∈ A.ends, ForwardEnd P i) ∧
      A.ends.length = k - 1 := by
  obtain ⟨L,hl,hf,hm⟩ := C.list hP d hd
  obtain ⟨A,hA⟩ := boundary_polygon (K) L d hm u v he
  refine ⟨A,?_,by rw [hA,List.length_map,hl]⟩
  intro i hi
  rw [hA] at hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  exact hf u hu

variable {g : ℕ} (D : ReferencePants R P g) (j : Fin (WP.dimension g n))

theorem chamber_cut (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (hs : IsSeparatingCut (D.sides j)) {l r : ℕ} (hc : (l - 1) + (r - 1) = n)
    (U : SingleChamber P (D.axis j) (D.sides j).left l)
    (V : SingleChamber P (D.axis j) (D.sides j).right r) :
    ∃ A : Cut D j, (∀ v ∈ ends A, ForwardEnd P v) ∧ (ends A).length = n := by
  obtain ⟨L,hL,h₁⟩ :=
    U.polygon hP _ (chamber_left (D.sides j) U) [] [(D.axis j).deck] rfl
  obtain ⟨M,hM,h₂⟩ :=
    V.polygon hP _ (chamber_right (D.sides j) V) [(D.axis j).deck] [] rfl
  refine ⟨.inl ⟨hs,L,M⟩,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (hL v) (hM v)
  change (L.ends ++ M.ends).length = _
  rw [List.length_append,h₁,h₂,hc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
