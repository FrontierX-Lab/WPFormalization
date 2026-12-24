import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChamberInclusion

/-! Geometric restriction onto the product of the actual fixed child marking groups. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (Aut : GeometricMarkingGroup P)
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (i₀ : Fin r)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m" c:max => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer R l P κ hi hs hd hf c
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l F (z c) (G c) (m c) rfl
local notation "ce" c:max => (Fintype.equivFin {j : Fin n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {i : Fin r × Fin 2 // (Q).edgeVertex i = c}).symm
local notation "PC" c:max => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce c)
local notation "PB" c:max => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be c)
local notation "T" => referenceOrderedOrientedStabilizer Aut a

local notation "childToNative" M:max c:max => (M c).equivalence.trans (m c).equivalence.symm
local notation "J" M:max c:max => (childToNative M c).trans (I c)
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)


include i₀ in
theorem child_product (Z : Fin (Q).components → Fixed)
    (idx : ∀ c, Fin ((Q).boundaryCount c) ≃ Fin (Z c).n)
    (hgenus : ∀ c, (Q).genus c = (Z c).g)
    (M : ∀ c, ChildMarking R l κ hi hs hd hf P c (Z c) (idx c)) :
    ∃ φ : T →* groups Z, Surjective φ ∧
      (∀ v : Vertex Γ a, ¬IsCyclic (CutTree.componentStabilizer Γ a v)) ∧
      (∀ (k : T) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
        (φ k = 1 ↔ ∀ v : Vertex Γ a, ∃ d : Deck Γ, ∀ b : Deck Γ,
          b • v = v → f.val b = d * b * d⁻¹)) ∧
      ∀ (k : T) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
        ∀ (c : Fin (Q).components) (ρ : Representation R) (x y : (Z c).Reps),
          x.val = restrictMarkedHolonomy (embed M c) ρ →
          y.val = restrictMarkedHolonomy (embed M c) ⟨ρ.hom.comp f.val.symm.toMonoidHom⟩ →
          BorderedWP.toMarkedClass y = φ k c • BorderedWP.toMarkedClass x := by
  have hEmbed := child_embedding R l P κ hi hs hd hf Z idx M
  have hWords := child_cuffs R l P κ hi hs hd hf Z idx M
  let K (c : Fin (Q).components) := (M c).plane
  have hK (c : Fin (Q).components) : IsotopicToIdentity (K c) := (M c).oriented
  have hJ (c : Fin (Q).components) (b : Deck (Z c).Source.val) (x : ℍ) :
      K c ((b : PSL2) • x) = ((((I c) ((childToNative M c) b)).val : Deck Γ) : PSL2) • K c x := by
    change K c ((b : PSL2) • x) = (((J M c) b).val : PSL2) • K c x
    rw [hEmbed]
    exact (M c).equivariant b x
  have hRelative (c : Fin (Q).components) (g : (Z c).M.geometricAut) :=
    child_relative R l κ hi hs hd hf P c (Z c) (hgenus c)
      ((originalPieceCuspWallOrder Q c).trans (idx c)) (M c) g.val (by
      obtain ⟨hw,geo,hGeo,hAct⟩ := ((Z c).M.geometric_mem _).mp g.property
      exact ⟨fun i => hw (((originalPieceCuspWallOrder Q c).trans (idx c)) i),geo,hGeo,hAct⟩)
  obtain ⟨φ,hOnto,hΦ⟩ := exists_original_child_product_restriction_surjective R l P Aut κ
    hi hs hd hf i₀ (fun c => (Z c).P) (fun c => (Z c).M) (fun c => childToNative M c)
    K hK hJ hWords hRelative
  refine ⟨φ,hOnto,?_,?_,?_⟩
  · exact original_native_regluing_stabilizers_noncyclic R l P κ hi hs hd hf
      (fun c => original_marked_chamber_stabilizer_noncyclic Γ a (V c) (Z c).Source (J M c))
  · intro k f hf'
    obtain ⟨E⟩ := oriented_transport R l κ hs hd P Aut i₀ k f hf'
    exact original_child_product_kernel_iff_chamberwise_inner R l P Aut κ hi hs hd hf i₀
      (fun c => (Z c).P) (fun c => (Z c).M) (fun c => J M c) K hK hJ hWords φ hΦ k f hf' E
  · intro k f hf' c ρ x y hx hy
    obtain ⟨E⟩ := oriented_transport R l κ hs hd P Aut i₀ k f hf'
    obtain ⟨d,hd⟩ := E.exists_return_deck hsimple i₀ (V c)
    rw [hΦ k f hf' E c d hd]
    have hJ' : (CutTree.componentStabilizer Γ a (V c)).subtype.comp (J M c).toMonoidHom =
        embed M c := MonoidHom.ext (hEmbed c)
    apply original_child_marked_class_restriction_equivariant a (Z c).P (Z c).M (V c) (J M c)
      f.val E.chambers E.equivariant d hd (Z c).act _ rfl ρ x y
    · exact hJ'.symm ▸ hx
    · exact hJ'.symm ▸ hy

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
