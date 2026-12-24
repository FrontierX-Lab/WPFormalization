import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface
import Papers.WP.Proof.Local.TupleIntegral.FrameConfiguration

/-! Actual primitive configurations in a root-closed ambient subgroup. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
namespace WP.V5.Local.RootWindow
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding WP.V5.Local.TupleIntegral

lemma primitive_comap_equiv (K : Subgroup PSL2) (e : PSL2 ≃* PSL2) (a : PSL2) :
    IsPrimitiveIn (K.comap e.toMonoidHom) a ↔ IsPrimitiveIn K (e a) := by
  constructor
  · rintro ⟨ha,hne,hp⟩
    refine ⟨ha,fun he => hne (e.injective (he.trans e.map_one.symm)),?_⟩
    intro b hb m hm he
    apply hp (e.symm b) (by simpa using hb) m hm
    apply e.injective
    simpa only [map_pow,e.apply_symm_apply] using he
  · rintro ⟨ha,hne,hp⟩
    refine ⟨ha,fun he => hne (by rw [he,e.map_one]),?_⟩
    intro b hb m hm he
    exact hp (e b) hb m hm (by rw [← map_pow e,he])

variable (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
  (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
include hRoot

lemma subgroupPSL_root_closed (b : PSL2) (hb : b ∈ Gamma.val.group)
    (m : ℕ) (hm : 0 < m) (hpow : b^m ∈ subgroupPSL Gamma H) : b ∈ subgroupPSL Gamma H := by
  obtain ⟨c,hc,he⟩ := Subgroup.mem_map.mp hpow
  let d : Deck Gamma := ⟨b,hb⟩
  have hdc : d^m = c := Subtype.ext he.symm
  exact Subgroup.mem_map.mpr ⟨d,hRoot d m hm (hdc.symm ▸ hc),rfl⟩

lemma primitive_subgroup_iff (a : PSL2) :
    IsPrimitiveIn (subgroupPSL Gamma H) a ↔ IsPrimitiveIn Gamma.val.group a ∧ a ∈ subgroupPSL Gamma H := by
  constructor
  · rintro ⟨ha,hne,hp⟩
    refine ⟨⟨subgroupPSL_le Gamma H ha,hne,?_⟩,ha⟩
    intro b hb m hm he
    exact hp b (subgroupPSL_root_closed Gamma H hRoot b hb m (by omega) (he.symm ▸ ha)) m hm he
  · rintro ⟨⟨ha,hne,hp⟩,hH⟩
    exact ⟨hH,hne,fun b hb m hm => hp b (subgroupPSL_le Gamma H hb) m hm⟩

/-- Both primitive orientations and parabolics are retained. There is no
free-geodesic-class replacement of the actual framed group membership. -/
theorem framed_primitive_subgroup_iff (h a : PSL2) :
    IsPrimitiveIn (frameDeck (subgroupSurface Gamma H) h) a ↔
      IsPrimitiveIn (frameDeck Gamma h) a ∧ h*a*h⁻¹ ∈ subgroupPSL Gamma H := by
  change IsPrimitiveIn ((subgroupPSL Gamma H).comap (MulAut.conj h).toMonoidHom) a ↔ _
  rw [primitive_comap_equiv,primitive_subgroup_iff Gamma H hRoot]
  exact and_congr (primitive_comap_equiv Gamma.val.group (MulAut.conj h) a).symm Iff.rfl

end WP.V5.Local.RootWindow
