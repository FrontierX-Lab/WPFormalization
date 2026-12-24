import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedStable

/-! Residual genus and smoothness after removing a proper elliptic component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)

open WP.AlgebraicGeometry.CurveGenus

section
variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g : ℕ}
    [IsReduced X] [IsReduced Z] [ConnectedSpace ↥X] [ConnectedSpace ↥Z]
    [IrreducibleSpace ↥Y] {p : X ⟶ pt K} {q : Y ⟶ pt K} {r : Z ⟶ pt K}
    {a : pt K ⟶ X} {b : pt K ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [IsClosedImmersion i] [IsClosedImmersion j]

theorem residual_field (ha : a ≫ p = 𝟙 _) (hi : i ≫ r = p) (hj : j ≫ r = q)
    (h : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (hy : PrestableFieldFibre q 1) (hz : PrestableFieldFibre r (g + 1)) (hn : ¬ Surjective j) :
    Nonempty (PrestableFieldFibre p g) ∧ SmoothAt p (a (IsLocalRing.closedPoint K)) := by
  let _ : IsProper r := hz.proper
  let _ : IsProper p := hi ▸ inferInstanceAs (IsProper (i ≫ r))
  let _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian r
  let _ : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace r
  let _ : IsNoetherian Z := ⟨⟩
  let _ : Nontrivial ↥Y := by
    rcases subsingleton_or_nontrivial ↥Y with he|he
    · have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
      rw [hy.dimension] at h₀
      norm_num at h₀
    exact he
  obtain ⟨hT,hI⟩ := complement h hc hn
  have hw : AtWorstNodal p := hi ▸ nodal r i hz.nodal _ hT hI hc
  let o := IsLocalRing.closedPoint K
  have he : j (b o) = i (a o) := congrArg (fun m => m o) h.w.symm
  refine ⟨?_,hi ▸ smooth_intersection r i hz.nodal _ hT hI (a o) ⟨b o,he⟩⟩
  have hd : topologicalKrullDim X = 1 := by
    refine (actualNodalCurve_dimensionLeOne p hw).antisymm ?_
    by_contra! hl
    let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let _ : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero
      (ENat.WithBot.lt_add_one_iff.mp (by simpa using hl))
    let _ : Subsingleton ↥X := subsingleton_of_preconnected_totallyDisconnected
    apply hn
    constructor
    intro z
    have hmem : z ∈ Set.range i ∪ Set.range j := hc.symm ▸ Set.mem_univ z
    rcases hmem with ⟨x,rfl⟩|hz'
    · exact ⟨b o,he.trans (congrArg i (Subsingleton.elim _ x))⟩
    exact hz'
  let d := Module.finrank K (nativeStructureCohomology p 1)
  let hp : PrestableFieldFibre p d := ⟨inferInstance,hd,
    actualProperReducedConnected_constants p a ha,
    actualProperNodalCurve_nativeH1_finite p hw,rfl,hw⟩
  obtain ⟨_,hgen⟩ := native p q r a b ha i j hi hj h hc hp hy
  have e : d + 1 = g + 1 := hgen.symm.trans hz.genus
  exact ⟨Nat.add_right_cancel e ▸ hp⟩

end

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g : ℕ}
    [ConnectedSpace ↥Z]
    [IrreducibleSpace ↥Y] {q : Y ⟶ pt K} {r : Z ⟶ pt K}
    {a : pt K ⟶ X} {b : pt K ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [IsClosedImmersion i] [IsClosedImmersion j]

theorem residual_avoids
    (h : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (hy : PrestableFieldFibre q 1) (hz : PrestableFieldFibre r (g + 1)) (hn : ¬ Surjective j) :
    ∀ x : Z, SmoothAt r x → x ∈ Set.range i → x ∉ Set.range j := by
  let _ : IsProper r := hz.proper
  let _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian r
  let _ : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace r
  let _ : IsNoetherian Z := ⟨⟩
  let _ : Nontrivial ↥Y := by
    rcases subsingleton_or_nontrivial ↥Y with he|he
    · have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
      rw [hy.dimension] at h₀
      norm_num at h₀
    exact he
  obtain ⟨hT,hI⟩ := complement h hc hn
  intro x hs hx hx'
  let _ : IsDomain (Z.presheaf.stalk x) := actualSmoothAt_stalk_isDomain r x hs
  obtain ⟨B,hB,hne,hxB⟩ := (show x ∈ otherComponentSet (Set.range j) from hI ▸ hx)
  exact hne (actual_uniqueComponent_of_integralStalk x B (Set.range j) hB hT hxB hx')

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
