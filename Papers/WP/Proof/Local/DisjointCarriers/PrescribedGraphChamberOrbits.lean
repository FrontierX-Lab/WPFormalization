import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCutChambers

/-! The actual chamber orbits of the original sewn parent are precisely
its original prescribed piece labels. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)

local notation "U[" i "]" => placedInterior (ρ := ρ) q i
local notation "J" => F.nativeAlgebra q
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)

/-- Every chosen original piece has its own chamber in the actual
upstairs parent complement. -/
theorem exists_prescribed_chamber_of_child_atlas (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (i : Fin D.components) :
    ∃ c : Vertex Γ cut, componentRegion Γ cut c = U[i] := by
  obtain ⟨z,hz⟩ := ((ρ i).property.core_interior_nonempty.image
    (Homeomorph.smul (q i)))
  have hzU : z ∈ U[i] := hz
  obtain ⟨c,hC,_⟩ := F.placed_core_eq_cut_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas i hzU
  exact ⟨c,hC⟩

theorem exists_prescribed_chamber (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (i : Fin D.components) :
    ∃ c : Vertex Γ cut, componentRegion Γ cut c = U[i] :=
  F.exists_prescribed_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) i

/-- Every actual upstairs chamber is a deck translate of a prescribed
one, on the exact same original conjugated child coordinates. -/
theorem exists_translate_prescribed_chamber_of_child_atlas (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (c : Vertex Γ cut) :
    ∃ (i : Fin D.components) (g : Deck Γ) (k : Vertex Γ cut),
      componentRegion Γ cut k = U[i] ∧ componentAction Γ cut g k = c := by
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  have hp : projection Γ z ∈ (F.projectedSideAxes q Γ)ᶜ := by
    rw [← hAxes]
    exact hz.1
  rw [F.complement_projectedSideAxes_eq_union_of_child_atlas q Γ hDeck hConnect hAtlas root] at hp
  obtain ⟨i,w,hw,hEq⟩ := mem_iUnion.mp hp
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ w z).mp hEq
  obtain ⟨k,hK⟩ := F.exists_prescribed_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas i
  refine ⟨i,g,k,hK,?_⟩
  have hwK : w ∈ componentRegion Γ cut k := hK.symm ▸ hw
  have hzGK : z ∈ componentRegion Γ cut (componentAction Γ cut g k) := by
    rw [componentRegion_move]
    exact ⟨w,hwK,hg⟩
  exact hzGK.2.symm.trans hz.2

theorem exists_translate_prescribed_chamber (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (c : Vertex Γ cut) :
    ∃ (i : Fin D.components) (g : Deck Γ) (k : Vertex Γ cut),
      componentRegion Γ cut k = U[i] ∧ componentAction Γ cut g k = c :=
  F.exists_translate_prescribed_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root c

/-- A parent conjugator from one prescribed chamber to another lands in
the original piece group, and the original piece labels are equal. -/
theorem translate_prescribed_chamber_label_and_stabilizer
    (hDeck : Deck Γ = H) (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    {i j : Fin D.components} {c d : Vertex Γ cut}
    (hc : componentRegion Γ cut c = U[i]) (hd : componentRegion Γ cut d = U[j])
    (g : Deck Γ) (hg : componentAction Γ cut g c = d) :
    i = j ∧ (g : PSL2) ∈ (J).group i := by
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  have hzI : z ∈ U[i] := hc ▸ hz
  have hgJ : (g : PSL2) • z ∈ U[j] := by
    rw [← hd,← hg,componentRegion_move]
    exact ⟨z,hz,rfl⟩
  have hRet := GraphSeam.ambient_interior_return (F.nativeGeometry q) hConnect
    (hDeck ▸ g.property) hzI hgJ
  exact ⟨hRet.1.symm,hRet.1 ▸ hRet.2⟩

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
