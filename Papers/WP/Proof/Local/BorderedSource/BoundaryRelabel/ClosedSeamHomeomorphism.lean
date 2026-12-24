import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ClosedSeamRegluing

/-! Closed regluing in both directions gives an actual homeomorphism
equivariant for the prescribed isomorphism of ambient deck groups. -/

noncomputable section
set_option autoImplicit false

open Set Topology

namespace WP.V5.Stage1.DisjointCarriers.GraphSeam

variable {V E G H X Y : Type*} [Group G] [Group H]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y]
  {A : Algebra V E G} {B : Algebra V E H} (P : Geometry A X) (Q : Geometry B Y)

local notation "C[" a "]" => closure (P.interior a)
local notation "D[" a "]" => closure (Q.interior a)

/-- The prescribed maps and their inverse closed-piece maps agree with one
homeomorphism upstairs, for the specified literal ambient deck isomorphism. -/
theorem exists_closed_regluing_homeomorph
    (m : generated A ≃* generated B) (M : V → X → Y) (N : V → Y → X)
    (f : X → Y) (g : Y → X)
    (hM : ∀ a, ContinuousOn (M a) C[a]) (hN : ∀ a, ContinuousOn (N a) D[a])
    (hMImage : ∀ a, MapsTo (M a) C[a] D[a]) (hNImage : ∀ a, MapsTo (N a) D[a] C[a])
    (hNM : ∀ a, EqOn (N a ∘ M a) id C[a]) (hMN : ∀ a, EqOn (M a ∘ N a) id D[a])
    (hf : ∀ (a : V) (k : generated A) (z : X), z ∈ C[a] →
      f (k.val • z) = (m k).val • M a z)
    (hg : ∀ (a : V) (k : generated B) (z : Y), z ∈ D[a] →
      g (k.val • z) = (m.symm k).val • N a z)
    (hGermP : ∀ x : X, ∃ (a b : V) (j k : generated A),
      (Homeomorph.smul j.val) '' C[a] ∪ (Homeomorph.smul k.val) '' C[b] ∈ 𝓝 x)
    (hGermQ : ∀ x : Y, ∃ (a b : V) (j k : generated B),
      (Homeomorph.smul j.val) '' D[a] ∪ (Homeomorph.smul k.val) '' D[b] ∈ 𝓝 x)
    (he : ∀ (k : generated A) (x : X), f (k.val • x) = (m k).val • f x) :
    ∃ F : X ≃ₜ Y, (∀ x, F x = f x) ∧
      ∀ (k : generated A) (x : X), F (k.val • x) = (m k).val • F x := by
  let i := (generated B).subtype.comp m.toMonoidHom
  let j := (generated A).subtype.comp m.symm.toMonoidHom
  have hF : Continuous f := continuous_closed_regluing_of_two_piece_germs P i M f hM hf hGermP
  have hG : Continuous g := continuous_closed_regluing_of_two_piece_germs Q j N g hN hg hGermQ
  have hCoverP (x : X) : ∃ (a : V) (k : generated A) (z : X), z ∈ C[a] ∧ k.val • z = x := by
    obtain ⟨a,b,j,k,hP⟩ := hGermP x
    rcases mem_of_mem_nhds hP with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · exact ⟨a,j,z,hz,rfl⟩
    · exact ⟨b,k,z,hz,rfl⟩
  have hCoverQ (x : Y) : ∃ (a : V) (k : generated B) (z : Y), z ∈ D[a] ∧ k.val • z = x := by
    obtain ⟨a,b,j,k,hQ⟩ := hGermQ x
    rcases mem_of_mem_nhds hQ with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · exact ⟨a,j,z,hz,rfl⟩
    · exact ⟨b,k,z,hz,rfl⟩
  have hGF : Function.LeftInverse g f := by
    intro x
    obtain ⟨a,k,z,hz,rfl⟩ := hCoverP x
    rw [hf a k z hz,hg a (m k) (M a z) (hMImage a hz),m.symm_apply_apply]
    exact congrArg (fun w => k.val • w) (hNM a hz)
  have hFG : Function.RightInverse g f := by
    intro x
    obtain ⟨a,k,z,hz,rfl⟩ := hCoverQ x
    rw [hg a k z hz,hf a (m.symm k) (N a z) (hNImage a hz),m.apply_symm_apply]
    exact congrArg (fun w => k.val • w) (hMN a hz)
  let F : X ≃ₜ Y := ⟨⟨f,g,hGF,hFG⟩,hF,hG⟩
  exact ⟨F,fun _ => rfl,he⟩

#print axioms exists_closed_regluing_homeomorph

end WP.V5.Stage1.DisjointCarriers.GraphSeam
