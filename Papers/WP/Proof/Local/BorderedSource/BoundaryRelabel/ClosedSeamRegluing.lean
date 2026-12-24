import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamClosedReturns

/-! Compatible maps on the literal closed pieces have a uniquely determined
equivariant extension. The proof of consistency uses the original short
seam words for closed returns. -/

noncomputable section
set_option autoImplicit false

open Set Topology

namespace WP.V5.Stage1.DisjointCarriers.GraphSeam

variable {V E G H X Y : Type*} [Group G] [Group H] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [MulAction H Y]
  {A : Algebra V E G} (P : Geometry A X)

/-- A vertex deck generator in the ambient graph group. -/
def vertexInGenerated (a : V) (g : A.group a) : generated A :=
  ⟨g,Subgroup.subset_closure (Or.inl ⟨a,g.property⟩)⟩

/-- A directed seam generator in the ambient graph group. -/
def seamInGenerated (e : E) : generated A :=
  ⟨A.transition e,Subgroup.subset_closure (Or.inr ⟨e,rfl⟩)⟩

variable (m : generated A →* H) (M : V → X → Y)

local notation "C[" a "]" => closure (P.interior a)
local notation "W[" a "]" => vertexInGenerated a

/-- It suffices to match vertex deck maps and the prescribed original
seam transfers on pairs of closed pieces that meet there. -/
theorem compatible_closed_returns (S : ClosedHalfplaneSeparation P)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    (hVert : ∀ (a : V) (g : A.group a) (z : X), z ∈ C[a] →
      M a (g.val • z) = m (W[a] g) • M a z)
    (hSeam : ∀ (e : E) (z : X), z ∈ C[A.origin (A.reverse e)] →
      A.transition e • z ∈ C[A.origin e] →
      M (A.origin e) (A.transition e • z) =
        m (seamInGenerated e) • M (A.origin (A.reverse e)) z)
    {a b : V} (g : generated A) (z : X) (hz : z ∈ C[b]) (hg : g.val • z ∈ C[a]) :
    M a (g.val • z) = m g • M b z := by
  obtain ⟨w,hw,hn⟩ := exists_short_route_of_closed_return P S hConnect g.property hz hg
  rcases Word.zero_or_one_crossing w hn with ⟨hEq,hk⟩ | ⟨e,hL,hR,k,j,hWord⟩
  · subst b
    let d : A.group a := ⟨g,hw ▸ hk⟩
    have he : W[a] d = g := Subtype.ext rfl
    rw [← he]
    exact hVert a d z hz
  · subst a
    subst b
    have hEq : g = W[A.origin e] k * seamInGenerated e * W[A.origin (A.reverse e)] j :=
      Subtype.ext (hw.symm.trans hWord)
    have hJ := Word.closed_core_preserved P _ j hz
    have hK : A.transition e • (j.val • z) ∈ C[A.origin e] := by
      have hBack := Word.closed_core_preserved P _ k⁻¹ hg
      rw [hEq] at hBack
      change k.val⁻¹ • ((k.val * A.transition e * j.val) • z) ∈ C[A.origin e] at hBack
      simpa only [mul_smul,inv_smul_smul] using hBack
    rw [hEq]
    change M (A.origin e) ((k.val * A.transition e * j.val) • z) = _
    rw [mul_smul,mul_smul,hVert _ k _ hK,hSeam e _ hJ hK,hVert _ j _ hz]
    simp only [map_mul,mul_smul]

/-- The one map on the ambient plane whose restriction to every translated
closed piece is the original piece map followed by the transported deck map. -/
theorem exists_equivariant_closed_regluing (S : ClosedHalfplaneSeparation P)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    (hVert : ∀ (a : V) (g : A.group a) (z : X), z ∈ C[a] →
      M a (g.val • z) = m (W[a] g) • M a z)
    (hSeam : ∀ (e : E) (z : X), z ∈ C[A.origin (A.reverse e)] →
      A.transition e • z ∈ C[A.origin e] →
      M (A.origin e) (A.transition e • z) =
        m (seamInGenerated e) • M (A.origin (A.reverse e)) z)
    (hCover : ∀ x : X, ∃ (a : V) (g : generated A) (z : X), z ∈ C[a] ∧ g.val • z = x) :
    ∃ f : X → Y,
      (∀ (a : V) (g : generated A) (z : X), z ∈ C[a] → f (g.val • z) = m g • M a z) ∧
      ∀ (g : generated A) (x : X), f (g.val • x) = m g • f x := by
  choose a g z hz he using hCover
  let f (x : X) := m (g x) • M (a x) (z x)
  have hRestrict (b : V) (k : generated A) (y : X) (hy : y ∈ C[b]) :
      f (k.val • y) = m k • M b y := by
    let x := k.val • y
    have hSame : ((g x)⁻¹).val • (k.val • y) = z x := by
      change (g x).val⁻¹ • x = z x
      calc
        (g x).val⁻¹ • x = (g x).val⁻¹ • ((g x).val • z x) :=
          congrArg (fun w => (g x).val⁻¹ • w) (he x).symm
        _ = z x := inv_smul_smul _ _
    have hMove : ((g x)⁻¹ * k).val • y = z x := by
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul] using hSame
    have hRet := compatible_closed_returns P m M S hConnect hVert hSeam
      ((g x)⁻¹*k) y hy (hMove.symm ▸ hz x)
    rw [hMove] at hRet
    change m (g x) • M (a x) (z x) = m k • M b y
    rw [hRet,← mul_smul,← map_mul,mul_inv_cancel_left]
  refine ⟨f,hRestrict,?_⟩
  intro k x
  calc
    f (k.val • x) = f ((k * g x).val • z x) := by
      rw [Subgroup.coe_mul,mul_smul,he x]
    _ = m (k*g x) • M (a x) (z x) := hRestrict _ _ _ (hz x)
    _ = m k • f x := by change _ = m k • (m (g x) • M (a x) (z x)); rw [map_mul,mul_smul]

/-- Two closed chamber germs suffice to check ambient continuity of the
equivariant extension, including on a lifted seam. -/
theorem continuous_closed_regluing_of_two_piece_germs [TopologicalSpace Y] [ContinuousConstSMul H Y]
    (f : X → Y) (hM : ∀ a, ContinuousOn (M a) C[a])
    (hf : ∀ (a : V) (g : generated A) (z : X), z ∈ C[a] →
      f (g.val • z) = m g • M a z)
    (hGerm : ∀ x : X, ∃ (a b : V) (g k : generated A),
      (Homeomorph.smul g.val) '' C[a] ∪ (Homeomorph.smul k.val) '' C[b] ∈ 𝓝 x) :
    Continuous f := by
  have hTile (a : V) (g : generated A) : ContinuousOn f ((Homeomorph.smul g.val) '' C[a]) := by
    let E : X ≃ₜ X := Homeomorph.smul g.val
    have hBack : MapsTo E.symm (E '' C[a]) C[a] := by
      rintro _ ⟨z,hz,rfl⟩
      simpa only [E.symm_apply_apply] using hz
    apply ((continuous_const_smul (m g)).comp_continuousOn
      ((hM a).comp E.symm.continuous.continuousOn hBack)).congr
    rintro _ ⟨z,hz,rfl⟩
    simp only [Function.comp_apply,E.symm_apply_apply]
    exact hf a g z hz
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨a,b,g,k,hG⟩ := hGerm x
  exact ((hTile a g).union_of_isClosed (hTile b k)
    ((Homeomorph.smul g.val).isClosedMap _ isClosed_closure)
    ((Homeomorph.smul k.val).isClosedMap _ isClosed_closure) x
    (mem_of_mem_nhds hG)).continuousAt hG

#print axioms compatible_closed_returns
#print axioms exists_equivariant_closed_regluing
#print axioms continuous_closed_regluing_of_two_piece_germs

end WP.V5.Stage1.DisjointCarriers.GraphSeam
