// Lean compiler output
// Module: LeanReceipts.Statement
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_List_range(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_List_zipWith___at___00List_zip_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_fls_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_fls_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_va_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_va_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_vb_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_vb_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_neg_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_neg_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_conj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_conj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_disj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_disj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_evalF(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* lp_LeanReceipts_evalF___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_satF(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_satF___boxed(lean_object*);
static const lean_ctor_object lp_LeanReceipts_parseLenF___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_parseLenF___closed__0 = (const lean_object*)&lp_LeanReceipts_parseLenF___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_parseLenF___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_parseLenF___closed__0_value)}};
static const lean_object* lp_LeanReceipts_parseLenF___closed__1 = (const lean_object*)&lp_LeanReceipts_parseLenF___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_parseLenF___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_parseLenF___closed__2 = (const lean_object*)&lp_LeanReceipts_parseLenF___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_parseLenF___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_parseLenF___closed__2_value)}};
static const lean_object* lp_LeanReceipts_parseLenF___closed__3 = (const lean_object*)&lp_LeanReceipts_parseLenF___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_parseLenF___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_parseLenF___closed__4 = (const lean_object*)&lp_LeanReceipts_parseLenF___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_parseLenF___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_parseLenF___closed__4_value)}};
static const lean_object* lp_LeanReceipts_parseLenF___closed__5 = (const lean_object*)&lp_LeanReceipts_parseLenF___closed__5_value;
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLenF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLenF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLen(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLen___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_satOfBits(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_satOfBits___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_mapTR_loop___at___00bitsOf_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_mapTR_loop___at___00bitsOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_bitsOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_bitsOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_zeros(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_litSat(uint8_t, uint8_t);
LEAN_EXPORT lean_object* lp_LeanReceipts_litSat___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_termSat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_termSat___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_any___at___00dnfVal_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_any___at___00dnfVal_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_dnfVal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_dnfVal___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00subcubes_spec__0(lean_object*, lean_object*);
static const lean_ctor_object lp_LeanReceipts_subcubes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_subcubes___closed__0 = (const lean_object*)&lp_LeanReceipts_subcubes___closed__0_value;
static const lean_array_object lp_LeanReceipts_subcubes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_LeanReceipts_subcubes___closed__1 = (const lean_object*)&lp_LeanReceipts_subcubes___closed__1_value;
LEAN_EXPORT lean_object* lp_LeanReceipts_subcubes(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_subcubes___boxed(lean_object*);
static const lean_ctor_object lp_LeanReceipts_ptA___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_ptA___closed__0 = (const lean_object*)&lp_LeanReceipts_ptA___closed__0_value;
LEAN_EXPORT lean_object* lp_LeanReceipts_ptA(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_ptA___boxed(lean_object*);
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_dnf7___closed__0 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__0_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__1 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__1_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__2 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__2_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__3 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__4 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__4_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__5 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__5_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__6 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__7 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__7_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__8 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__8_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__9 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__0_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__10 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__10_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__11 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__11_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__12 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__12_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__13 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__13_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__14 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_dnf7___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__14_value)}};
static const lean_object* lp_LeanReceipts_dnf7___closed__15 = (const lean_object*)&lp_LeanReceipts_dnf7___closed__15_value;
LEAN_EXPORT uint8_t lp_LeanReceipts_dnf7(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_dnf7___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check7_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check7_spec__0___boxed(lean_object*);
static lean_once_cell_t lp_LeanReceipts_check7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_check7___closed__0;
static lean_once_cell_t lp_LeanReceipts_check7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_LeanReceipts_check7___closed__1;
LEAN_EXPORT uint8_t lp_LeanReceipts_check7;
static lean_once_cell_t lp_LeanReceipts_A8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A8___closed__0;
static lean_once_cell_t lp_LeanReceipts_A8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A8___closed__1;
static lean_once_cell_t lp_LeanReceipts_A8___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A8___closed__2;
static lean_once_cell_t lp_LeanReceipts_A8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A8___closed__3;
static lean_once_cell_t lp_LeanReceipts_A8___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A8___closed__4;
static lean_once_cell_t lp_LeanReceipts_A8___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A8___closed__5;
LEAN_EXPORT lean_object* lp_LeanReceipts_A8;
LEAN_EXPORT uint8_t lp_LeanReceipts_List_any___at___00check8_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_any___at___00check8_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check8_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check8_spec__1___boxed(lean_object*);
static lean_once_cell_t lp_LeanReceipts_check8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_check8___closed__0;
static lean_once_cell_t lp_LeanReceipts_check8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_LeanReceipts_check8___closed__1;
LEAN_EXPORT uint8_t lp_LeanReceipts_check8;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__4_value)}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__0 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__0_value)}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__1 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__1_value)}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__2 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__0_value)}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__3 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__3_value)}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__4 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__5 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__2_value),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__5_value)}};
static const lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__6 = (const lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__6_value;
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00s2wall_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___boxed(lean_object*);
static lean_once_cell_t lp_LeanReceipts_s2wall___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_LeanReceipts_s2wall___closed__0;
LEAN_EXPORT uint8_t lp_LeanReceipts_s2wall;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__0 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__0_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__1 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__1_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__2 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__3 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__4 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__4_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__5 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__6 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__6_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__7 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__7_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__8 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__8_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__9 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__9_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__10 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__10_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__11 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__1_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__12 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__12_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__13 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__13_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__14 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__14_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__15 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__15_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__15_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__16 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__16_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__17 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__17_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__17_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__18 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__18_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__18_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__19 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__19_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__2_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__20 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__20_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__20_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__21 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__21_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__21_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__22 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__22_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__22_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__23 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__23_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__23_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__24 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__24_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__24_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__25 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__25_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__25_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__26 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__26_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__1_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__27 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__27_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__27_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__28 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__28_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__28_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__29 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__29_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__29_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__30 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__30_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__30_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__31 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__31_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__31_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__32 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__32_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__32_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__33 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__33_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__33_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__34 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__34_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__2_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__35 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__35_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__35_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__36 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__36_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__36_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__37 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__37_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__37_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__38 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__38_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__38_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__39 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__39_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__39_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__40 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__40_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__40_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__41 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__41_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__28_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__42 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__42_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__42_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__43 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__43_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__43_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__44 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__44_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__44_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__45 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__45_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__45_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__46 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__46_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__46_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__47 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__47_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__29_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__48 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__48_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__48_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__49 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__49_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__49_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__50 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__50_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__50_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__51 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__51_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__51_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__52 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__52_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_dnf10___closed__53 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__53_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__53_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__54 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__54_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__54_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__55 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__55_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__55_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__56 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__56_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__56_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__57 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__57_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__57_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__58 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__58_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__58_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__59 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__59_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__59_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__60 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__60_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__60_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__61 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__61_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__61_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__62 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__62_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__54_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__63 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__63_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__63_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__64 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__64_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__64_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__65 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__65_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__65_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__66 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__66_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__66_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__67 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__67_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__67_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__68 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__68_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__68_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__69 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__69_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__69_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__70 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__70_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__65_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__71 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__71_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__71_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__72 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__72_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__72_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__73 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__73_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__73_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__74 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__74_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__74_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__75 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__75_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__12_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__76 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__76_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__76_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__77 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__77_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__77_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__78 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__78_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__78_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__79 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__79_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__79_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__80 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__80_value;
static const lean_ctor_object lp_LeanReceipts_dnf10___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__80_value)}};
static const lean_object* lp_LeanReceipts_dnf10___closed__81 = (const lean_object*)&lp_LeanReceipts_dnf10___closed__81_value;
LEAN_EXPORT uint8_t lp_LeanReceipts_dnf10(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_dnf10___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check10_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check10_spec__0___boxed(lean_object*);
static lean_once_cell_t lp_LeanReceipts_check10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_check10___closed__0;
static lean_once_cell_t lp_LeanReceipts_check10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_LeanReceipts_check10___closed__1;
LEAN_EXPORT uint8_t lp_LeanReceipts_check10;
static lean_once_cell_t lp_LeanReceipts_A10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A10___closed__0;
static lean_once_cell_t lp_LeanReceipts_A10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A10___closed__1;
static lean_once_cell_t lp_LeanReceipts_A10___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A10___closed__2;
static lean_once_cell_t lp_LeanReceipts_A10___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A10___closed__3;
static lean_once_cell_t lp_LeanReceipts_A10___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A10___closed__4;
static lean_once_cell_t lp_LeanReceipts_A10___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A10___closed__5;
LEAN_EXPORT lean_object* lp_LeanReceipts_A10;
LEAN_EXPORT uint8_t lp_LeanReceipts_litOf(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_litOf___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_patOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_patOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_patCheck10(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_patCheck10___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_allPat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_allPat___boxed(lean_object*, lean_object*);
static lean_once_cell_t lp_LeanReceipts_A12___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12___closed__0;
static lean_once_cell_t lp_LeanReceipts_A12___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12___closed__1;
static lean_once_cell_t lp_LeanReceipts_A12___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12___closed__2;
static lean_once_cell_t lp_LeanReceipts_A12___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12___closed__3;
static lean_once_cell_t lp_LeanReceipts_A12___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12___closed__4;
static lean_once_cell_t lp_LeanReceipts_A12___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12___closed__5;
LEAN_EXPORT lean_object* lp_LeanReceipts_A12;
LEAN_EXPORT uint8_t lp_LeanReceipts_patCheck12(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_patCheck12___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_allPat12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_allPat12___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_A3set(lean_object*);
static lean_once_cell_t lp_LeanReceipts_A5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__0;
static lean_once_cell_t lp_LeanReceipts_A5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__1;
static lean_once_cell_t lp_LeanReceipts_A5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__2;
static lean_once_cell_t lp_LeanReceipts_A5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__3;
static lean_once_cell_t lp_LeanReceipts_A5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__4;
static lean_once_cell_t lp_LeanReceipts_A5___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__5;
static lean_once_cell_t lp_LeanReceipts_A5___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__6;
static lean_once_cell_t lp_LeanReceipts_A5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__7;
static lean_once_cell_t lp_LeanReceipts_A5___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__8;
static lean_once_cell_t lp_LeanReceipts_A5___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__9;
static lean_once_cell_t lp_LeanReceipts_A5___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__10;
static lean_once_cell_t lp_LeanReceipts_A5___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__11;
static lean_once_cell_t lp_LeanReceipts_A5___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__12;
static lean_once_cell_t lp_LeanReceipts_A5___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__13;
static lean_once_cell_t lp_LeanReceipts_A5___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__14;
static lean_once_cell_t lp_LeanReceipts_A5___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__15;
static lean_once_cell_t lp_LeanReceipts_A5___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__16;
static lean_once_cell_t lp_LeanReceipts_A5___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__17;
static lean_once_cell_t lp_LeanReceipts_A5___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__18;
static lean_once_cell_t lp_LeanReceipts_A5___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__19;
static lean_once_cell_t lp_LeanReceipts_A5___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__20;
static lean_once_cell_t lp_LeanReceipts_A5___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A5___closed__21;
LEAN_EXPORT lean_object* lp_LeanReceipts_A5;
static lean_once_cell_t lp_LeanReceipts_A6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__0;
static lean_once_cell_t lp_LeanReceipts_A6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__1;
static lean_once_cell_t lp_LeanReceipts_A6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__2;
static lean_once_cell_t lp_LeanReceipts_A6___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__3;
static lean_once_cell_t lp_LeanReceipts_A6___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__4;
static lean_once_cell_t lp_LeanReceipts_A6___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__5;
static lean_once_cell_t lp_LeanReceipts_A6___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__6;
static lean_once_cell_t lp_LeanReceipts_A6___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__7;
static lean_once_cell_t lp_LeanReceipts_A6___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__8;
static lean_once_cell_t lp_LeanReceipts_A6___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__9;
static lean_once_cell_t lp_LeanReceipts_A6___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__10;
static lean_once_cell_t lp_LeanReceipts_A6___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A6___closed__11;
LEAN_EXPORT lean_object* lp_LeanReceipts_A6;
static const lean_ctor_object lp_LeanReceipts_A7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_A7___closed__0 = (const lean_object*)&lp_LeanReceipts_A7___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__0_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__1 = (const lean_object*)&lp_LeanReceipts_A7___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__1_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__2 = (const lean_object*)&lp_LeanReceipts_A7___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__2_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__3 = (const lean_object*)&lp_LeanReceipts_A7___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__3_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__4 = (const lean_object*)&lp_LeanReceipts_A7___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__4_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__5 = (const lean_object*)&lp_LeanReceipts_A7___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__5_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__6 = (const lean_object*)&lp_LeanReceipts_A7___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__6_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__7 = (const lean_object*)&lp_LeanReceipts_A7___closed__7_value;
static lean_once_cell_t lp_LeanReceipts_A7___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__8;
static lean_once_cell_t lp_LeanReceipts_A7___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__9;
static lean_once_cell_t lp_LeanReceipts_A7___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__10;
static lean_once_cell_t lp_LeanReceipts_A7___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__11;
static lean_once_cell_t lp_LeanReceipts_A7___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__12;
static lean_once_cell_t lp_LeanReceipts_A7___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__13;
static lean_once_cell_t lp_LeanReceipts_A7___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__14;
static lean_once_cell_t lp_LeanReceipts_A7___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__15;
static const lean_ctor_object lp_LeanReceipts_A7___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_ptA___closed__0_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__16 = (const lean_object*)&lp_LeanReceipts_A7___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__16_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__17 = (const lean_object*)&lp_LeanReceipts_A7___closed__17_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__17_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__18 = (const lean_object*)&lp_LeanReceipts_A7___closed__18_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__18_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__19 = (const lean_object*)&lp_LeanReceipts_A7___closed__19_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__19_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__20 = (const lean_object*)&lp_LeanReceipts_A7___closed__20_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__20_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__21 = (const lean_object*)&lp_LeanReceipts_A7___closed__21_value;
static const lean_ctor_object lp_LeanReceipts_A7___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__21_value)}};
static const lean_object* lp_LeanReceipts_A7___closed__22 = (const lean_object*)&lp_LeanReceipts_A7___closed__22_value;
static lean_once_cell_t lp_LeanReceipts_A7___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__23;
static lean_once_cell_t lp_LeanReceipts_A7___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__24;
static lean_once_cell_t lp_LeanReceipts_A7___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__25;
static lean_once_cell_t lp_LeanReceipts_A7___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__26;
static lean_once_cell_t lp_LeanReceipts_A7___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__27;
static lean_once_cell_t lp_LeanReceipts_A7___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__28;
static lean_once_cell_t lp_LeanReceipts_A7___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__29;
static lean_once_cell_t lp_LeanReceipts_A7___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__30;
static lean_once_cell_t lp_LeanReceipts_A7___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__31;
static lean_once_cell_t lp_LeanReceipts_A7___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__32;
static lean_once_cell_t lp_LeanReceipts_A7___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A7___closed__33;
LEAN_EXPORT lean_object* lp_LeanReceipts_A7;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_ptA___closed__0_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__0 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__0_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__1 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__1_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__2 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__2_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__3 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__3_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__4 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__4_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__5 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__5_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__6 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__0_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__7 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__7_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__8 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__8_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__9 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__9_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__10 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__10_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__11 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__11_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__12 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__1_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__13 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__13_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__14 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__14_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__15 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__15_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__15_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__16 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__16_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__17 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__17_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__7_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__18 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__18_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__18_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__19 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__19_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__19_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__20 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__20_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__20_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__21 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__21_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__21_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__22 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__22_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__3_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__23 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__23_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__23_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__24 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__24_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__24_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__25 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__25_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__4_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__26 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__26_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__26_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__27 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__27_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__5_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__28 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__28_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__20_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__29 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__29_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__29_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__30 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__30_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__30_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_Cert5___closed__31 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__31_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__28_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__31_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__32 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__32_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__27_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__32_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__33 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__33_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__25_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__33_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__34 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__34_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__22_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__34_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__35 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__35_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_A7___closed__22_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__35_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__36 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__36_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__17_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__36_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__37 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__37_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__12_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__37_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__38 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__38_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_A7___closed__7_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__38_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__39 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__39_value;
static const lean_ctor_object lp_LeanReceipts_Cert5___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_Cert5___closed__6_value),((lean_object*)&lp_LeanReceipts_Cert5___closed__39_value)}};
static const lean_object* lp_LeanReceipts_Cert5___closed__40 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__40_value;
LEAN_EXPORT const lean_object* lp_LeanReceipts_Cert5 = (const lean_object*)&lp_LeanReceipts_Cert5___closed__40_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__1_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__0 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__56_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__1 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__1_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__2 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__2_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__3 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__3_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__4 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__13_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__5 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__5_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__6 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__6_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__7 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__7_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__8 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf7___closed__4_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__9 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__9_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__10 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__10_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__11 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__76_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__12 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__12_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__13 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__13_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__14 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf10___closed__65_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__15 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__15_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__15_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__16 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_dnf8n___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_dnf8n___closed__16_value)}};
static const lean_object* lp_LeanReceipts_dnf8n___closed__17 = (const lean_object*)&lp_LeanReceipts_dnf8n___closed__17_value;
LEAN_EXPORT uint8_t lp_LeanReceipts_dnf8n(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_dnf8n___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check8full_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check8full_spec__0___boxed(lean_object*);
static lean_once_cell_t lp_LeanReceipts_check8full___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_check8full___closed__0;
static lean_once_cell_t lp_LeanReceipts_check8full___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_LeanReceipts_check8full___closed__1;
LEAN_EXPORT uint8_t lp_LeanReceipts_check8full;
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_v_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_v_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_f_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_f_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_fail_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_fail_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_neg_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_neg_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_and_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_and_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_or_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_or_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_shapeOf(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_negDepth(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_negDepth___boxed(lean_object*);
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__9_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__0 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__0_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__1 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__1_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__2 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__2_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__3 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__3_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__4 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__25_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__5 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__5_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__6 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__13_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__7 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__7_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__8 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__8_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__9 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__9_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__10 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__10_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__11 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__11_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__12 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__12_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__13 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__13_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__14 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__19_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__15 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__15_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__15_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__16 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__16_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__17 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__17_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__17_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__18 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__18_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__18_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__19 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__19_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__28_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__20 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__20_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__20_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__21 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__21_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__15_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__22 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__22_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__22_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__23 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__23_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__23_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__24 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__24_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__24_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__25 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__25_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__16_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__26 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__26_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__26_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__27 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__27_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__27_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__28 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__28_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__8_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__29 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__29_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__29_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__30 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__30_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__30_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__31 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__31_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__31_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__32 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__32_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__32_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__33 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__33_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__33_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__34 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__34_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__19_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__35 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__35_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__35_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__36 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__36_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__36_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__37 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__37_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__37_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__38 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__38_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__38_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__39 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__39_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__2_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__40 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__40_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__40_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__41 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__41_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__41_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__42 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__42_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__42_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__43 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__43_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__43_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__44 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__44_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__44_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__45 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__45_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__45_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__46 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__46_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__15_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__47 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__47_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__47_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__48 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__48_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__48_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__49 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__49_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__49_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__50 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__50_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__17_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__51 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__51_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__51_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__52 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__52_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__18_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__53 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__53_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__53_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__54 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__54_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__54_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__55 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__55_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__55_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__56 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__56_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__56_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__57 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__57_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__57_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__58 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__58_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__23_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__59 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__59_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__59_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__60 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__60_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__60_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__61 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__61_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__61_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__62 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__62_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__14_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__63 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__63_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__63_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__64 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__64_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__64_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__65 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__65_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__65_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__66 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__66_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__66_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__67 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__67_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__4_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__68 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__68_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__68_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__69 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__69_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__69_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__70 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__70_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__70_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__71 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__71_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__71_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__72 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__72_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__5_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__73 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__73_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__73_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__74 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__74_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__74_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__75 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__75_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__75_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__76 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__76_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__76_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_wpts12___closed__77 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__77_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__72_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__77_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__78 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__78_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__67_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__78_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__79 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__79_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__62_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__79_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__80 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__80_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__58_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__80_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__81 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__81_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__52_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__81_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__82 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__82_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__50_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__82_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__83 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__83_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__46_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__83_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__84 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__84_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__39_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__84_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__85 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__85_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__34_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__85_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__86 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__86_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__28_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__86_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__87 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__87_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__25_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__87_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__88 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__88_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__21_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__88_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__89 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__89_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__19_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__89_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__90 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__90_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__14_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__90_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__91 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__91_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__12_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__91_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__92 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__92_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__6_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__92_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__93 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__93_value;
static const lean_ctor_object lp_LeanReceipts_wpts12___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_wpts12___closed__4_value),((lean_object*)&lp_LeanReceipts_wpts12___closed__93_value)}};
static const lean_object* lp_LeanReceipts_wpts12___closed__94 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__94_value;
LEAN_EXPORT const lean_object* lp_LeanReceipts_wpts12 = (const lean_object*)&lp_LeanReceipts_wpts12___closed__94_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_wts12___closed__0 = (const lean_object*)&lp_LeanReceipts_wts12___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__0_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__1 = (const lean_object*)&lp_LeanReceipts_wts12___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__1_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__2 = (const lean_object*)&lp_LeanReceipts_wts12___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__2_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__3 = (const lean_object*)&lp_LeanReceipts_wts12___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__3_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__4 = (const lean_object*)&lp_LeanReceipts_wts12___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__4_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__5 = (const lean_object*)&lp_LeanReceipts_wts12___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__5_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__6 = (const lean_object*)&lp_LeanReceipts_wts12___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__6_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__7 = (const lean_object*)&lp_LeanReceipts_wts12___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__7_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__8 = (const lean_object*)&lp_LeanReceipts_wts12___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__8_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__9 = (const lean_object*)&lp_LeanReceipts_wts12___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__9_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__10 = (const lean_object*)&lp_LeanReceipts_wts12___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__10_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__11 = (const lean_object*)&lp_LeanReceipts_wts12___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__11_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__12 = (const lean_object*)&lp_LeanReceipts_wts12___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__12_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__13 = (const lean_object*)&lp_LeanReceipts_wts12___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__13_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__14 = (const lean_object*)&lp_LeanReceipts_wts12___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__14_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__15 = (const lean_object*)&lp_LeanReceipts_wts12___closed__15_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__15_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__16 = (const lean_object*)&lp_LeanReceipts_wts12___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_wts12___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wts12___closed__16_value)}};
static const lean_object* lp_LeanReceipts_wts12___closed__17 = (const lean_object*)&lp_LeanReceipts_wts12___closed__17_value;
LEAN_EXPORT const lean_object* lp_LeanReceipts_wts12 = (const lean_object*)&lp_LeanReceipts_wts12___closed__17_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__41_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__0 = (const lean_object*)&lp_LeanReceipts_off12___closed__0_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__0_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__1 = (const lean_object*)&lp_LeanReceipts_off12___closed__1_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__1_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__2 = (const lean_object*)&lp_LeanReceipts_off12___closed__2_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__2_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__3 = (const lean_object*)&lp_LeanReceipts_off12___closed__3_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__3_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__4 = (const lean_object*)&lp_LeanReceipts_off12___closed__4_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__42_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__5 = (const lean_object*)&lp_LeanReceipts_off12___closed__5_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__5_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__6 = (const lean_object*)&lp_LeanReceipts_off12___closed__6_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__6_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__7 = (const lean_object*)&lp_LeanReceipts_off12___closed__7_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__7_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__8 = (const lean_object*)&lp_LeanReceipts_off12___closed__8_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__28_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__9 = (const lean_object*)&lp_LeanReceipts_off12___closed__9_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__9_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__10 = (const lean_object*)&lp_LeanReceipts_off12___closed__10_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__23_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__11 = (const lean_object*)&lp_LeanReceipts_off12___closed__11_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__11_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__12 = (const lean_object*)&lp_LeanReceipts_off12___closed__12_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__0_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__13 = (const lean_object*)&lp_LeanReceipts_off12___closed__13_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__13_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__14 = (const lean_object*)&lp_LeanReceipts_off12___closed__14_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__14_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__15 = (const lean_object*)&lp_LeanReceipts_off12___closed__15_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__15_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__16 = (const lean_object*)&lp_LeanReceipts_off12___closed__16_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LeanReceipts_off12___closed__17 = (const lean_object*)&lp_LeanReceipts_off12___closed__17_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__12_value),((lean_object*)&lp_LeanReceipts_off12___closed__17_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__18 = (const lean_object*)&lp_LeanReceipts_off12___closed__18_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__10_value),((lean_object*)&lp_LeanReceipts_off12___closed__18_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__19 = (const lean_object*)&lp_LeanReceipts_off12___closed__19_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__8_value),((lean_object*)&lp_LeanReceipts_off12___closed__19_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__20 = (const lean_object*)&lp_LeanReceipts_off12___closed__20_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__4_value),((lean_object*)&lp_LeanReceipts_off12___closed__20_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__21 = (const lean_object*)&lp_LeanReceipts_off12___closed__21_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__24_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__22 = (const lean_object*)&lp_LeanReceipts_off12___closed__22_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__22_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__23 = (const lean_object*)&lp_LeanReceipts_off12___closed__23_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__23_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__24 = (const lean_object*)&lp_LeanReceipts_off12___closed__24_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__2_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__25 = (const lean_object*)&lp_LeanReceipts_off12___closed__25_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__25_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__26 = (const lean_object*)&lp_LeanReceipts_off12___closed__26_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__26_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__27 = (const lean_object*)&lp_LeanReceipts_off12___closed__27_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__27_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__28 = (const lean_object*)&lp_LeanReceipts_off12___closed__28_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__28_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__29 = (const lean_object*)&lp_LeanReceipts_off12___closed__29_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__29_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__30 = (const lean_object*)&lp_LeanReceipts_off12___closed__30_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__29_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__31 = (const lean_object*)&lp_LeanReceipts_off12___closed__31_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__31_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__32 = (const lean_object*)&lp_LeanReceipts_off12___closed__32_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__32_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__33 = (const lean_object*)&lp_LeanReceipts_off12___closed__33_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__33_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__34 = (const lean_object*)&lp_LeanReceipts_off12___closed__34_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__34_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__35 = (const lean_object*)&lp_LeanReceipts_off12___closed__35_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__10_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__36 = (const lean_object*)&lp_LeanReceipts_off12___closed__36_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__36_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__37 = (const lean_object*)&lp_LeanReceipts_off12___closed__37_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__37_value),((lean_object*)&lp_LeanReceipts_off12___closed__21_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__38 = (const lean_object*)&lp_LeanReceipts_off12___closed__38_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__35_value),((lean_object*)&lp_LeanReceipts_off12___closed__38_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__39 = (const lean_object*)&lp_LeanReceipts_off12___closed__39_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__30_value),((lean_object*)&lp_LeanReceipts_off12___closed__39_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__40 = (const lean_object*)&lp_LeanReceipts_off12___closed__40_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__24_value),((lean_object*)&lp_LeanReceipts_off12___closed__40_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__41 = (const lean_object*)&lp_LeanReceipts_off12___closed__41_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__59_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__42 = (const lean_object*)&lp_LeanReceipts_off12___closed__42_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__42_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__43 = (const lean_object*)&lp_LeanReceipts_off12___closed__43_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__43_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__44 = (const lean_object*)&lp_LeanReceipts_off12___closed__44_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__35_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__45 = (const lean_object*)&lp_LeanReceipts_off12___closed__45_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__45_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__46 = (const lean_object*)&lp_LeanReceipts_off12___closed__46_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__46_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__47 = (const lean_object*)&lp_LeanReceipts_off12___closed__47_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__47_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__48 = (const lean_object*)&lp_LeanReceipts_off12___closed__48_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__45_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__49 = (const lean_object*)&lp_LeanReceipts_off12___closed__49_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__49_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__50 = (const lean_object*)&lp_LeanReceipts_off12___closed__50_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__50_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__51 = (const lean_object*)&lp_LeanReceipts_off12___closed__51_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__46_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__52 = (const lean_object*)&lp_LeanReceipts_off12___closed__52_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__52_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__53 = (const lean_object*)&lp_LeanReceipts_off12___closed__53_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__53_value),((lean_object*)&lp_LeanReceipts_off12___closed__41_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__54 = (const lean_object*)&lp_LeanReceipts_off12___closed__54_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__51_value),((lean_object*)&lp_LeanReceipts_off12___closed__54_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__55 = (const lean_object*)&lp_LeanReceipts_off12___closed__55_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__48_value),((lean_object*)&lp_LeanReceipts_off12___closed__55_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__56 = (const lean_object*)&lp_LeanReceipts_off12___closed__56_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__44_value),((lean_object*)&lp_LeanReceipts_off12___closed__56_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__57 = (const lean_object*)&lp_LeanReceipts_off12___closed__57_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__17_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__58 = (const lean_object*)&lp_LeanReceipts_off12___closed__58_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__58_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__59 = (const lean_object*)&lp_LeanReceipts_off12___closed__59_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__25_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__60 = (const lean_object*)&lp_LeanReceipts_off12___closed__60_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__60_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__61 = (const lean_object*)&lp_LeanReceipts_off12___closed__61_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__61_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__62 = (const lean_object*)&lp_LeanReceipts_off12___closed__62_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__62_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__63 = (const lean_object*)&lp_LeanReceipts_off12___closed__63_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__63_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__64 = (const lean_object*)&lp_LeanReceipts_off12___closed__64_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__31_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__65 = (const lean_object*)&lp_LeanReceipts_off12___closed__65_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__65_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__66 = (const lean_object*)&lp_LeanReceipts_off12___closed__66_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__66_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__67 = (const lean_object*)&lp_LeanReceipts_off12___closed__67_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__3_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__68 = (const lean_object*)&lp_LeanReceipts_off12___closed__68_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__68_value),((lean_object*)&lp_LeanReceipts_off12___closed__57_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__69 = (const lean_object*)&lp_LeanReceipts_off12___closed__69_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__67_value),((lean_object*)&lp_LeanReceipts_off12___closed__69_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__70 = (const lean_object*)&lp_LeanReceipts_off12___closed__70_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__64_value),((lean_object*)&lp_LeanReceipts_off12___closed__70_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__71 = (const lean_object*)&lp_LeanReceipts_off12___closed__71_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__59_value),((lean_object*)&lp_LeanReceipts_off12___closed__71_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__72 = (const lean_object*)&lp_LeanReceipts_off12___closed__72_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__26_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__73 = (const lean_object*)&lp_LeanReceipts_off12___closed__73_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__73_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__74 = (const lean_object*)&lp_LeanReceipts_off12___closed__74_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__74_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__75 = (const lean_object*)&lp_LeanReceipts_off12___closed__75_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__2_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__76 = (const lean_object*)&lp_LeanReceipts_off12___closed__76_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__76_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__77 = (const lean_object*)&lp_LeanReceipts_off12___closed__77_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__1_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__78 = (const lean_object*)&lp_LeanReceipts_off12___closed__78_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__78_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__79 = (const lean_object*)&lp_LeanReceipts_off12___closed__79_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__79_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__80 = (const lean_object*)&lp_LeanReceipts_off12___closed__80_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__63_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__81 = (const lean_object*)&lp_LeanReceipts_off12___closed__81_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__81_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__82 = (const lean_object*)&lp_LeanReceipts_off12___closed__82_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__82_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__83 = (const lean_object*)&lp_LeanReceipts_off12___closed__83_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__83_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__84 = (const lean_object*)&lp_LeanReceipts_off12___closed__84_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__84_value),((lean_object*)&lp_LeanReceipts_off12___closed__72_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__85 = (const lean_object*)&lp_LeanReceipts_off12___closed__85_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__80_value),((lean_object*)&lp_LeanReceipts_off12___closed__85_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__86 = (const lean_object*)&lp_LeanReceipts_off12___closed__86_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__77_value),((lean_object*)&lp_LeanReceipts_off12___closed__86_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__87 = (const lean_object*)&lp_LeanReceipts_off12___closed__87_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__75_value),((lean_object*)&lp_LeanReceipts_off12___closed__87_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__88 = (const lean_object*)&lp_LeanReceipts_off12___closed__88_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__82_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__89 = (const lean_object*)&lp_LeanReceipts_off12___closed__89_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__89_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__90 = (const lean_object*)&lp_LeanReceipts_off12___closed__90_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__81_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__91 = (const lean_object*)&lp_LeanReceipts_off12___closed__91_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__91_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__92 = (const lean_object*)&lp_LeanReceipts_off12___closed__92_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__92_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__93 = (const lean_object*)&lp_LeanReceipts_off12___closed__93_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__10_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__94 = (const lean_object*)&lp_LeanReceipts_off12___closed__94_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__95_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__94_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__95 = (const lean_object*)&lp_LeanReceipts_off12___closed__95_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__96_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__95_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__96 = (const lean_object*)&lp_LeanReceipts_off12___closed__96_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__97_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__96_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__97 = (const lean_object*)&lp_LeanReceipts_off12___closed__97_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__98_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_Cert5___closed__25_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__98 = (const lean_object*)&lp_LeanReceipts_off12___closed__98_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__99_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__98_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__99 = (const lean_object*)&lp_LeanReceipts_off12___closed__99_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__100_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__99_value),((lean_object*)&lp_LeanReceipts_off12___closed__88_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__100 = (const lean_object*)&lp_LeanReceipts_off12___closed__100_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__101_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__97_value),((lean_object*)&lp_LeanReceipts_off12___closed__100_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__101 = (const lean_object*)&lp_LeanReceipts_off12___closed__101_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__102_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__93_value),((lean_object*)&lp_LeanReceipts_off12___closed__101_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__102 = (const lean_object*)&lp_LeanReceipts_off12___closed__102_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__103_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__90_value),((lean_object*)&lp_LeanReceipts_off12___closed__102_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__103 = (const lean_object*)&lp_LeanReceipts_off12___closed__103_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__104_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__42_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__104 = (const lean_object*)&lp_LeanReceipts_off12___closed__104_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__105_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__104_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__105 = (const lean_object*)&lp_LeanReceipts_off12___closed__105_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__106_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__6_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__106 = (const lean_object*)&lp_LeanReceipts_off12___closed__106_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__107_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__106_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__107 = (const lean_object*)&lp_LeanReceipts_off12___closed__107_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__108_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_A7___closed__17_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__108 = (const lean_object*)&lp_LeanReceipts_off12___closed__108_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__109_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__108_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__109 = (const lean_object*)&lp_LeanReceipts_off12___closed__109_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__110_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__109_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__110 = (const lean_object*)&lp_LeanReceipts_off12___closed__110_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__111_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__110_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__111 = (const lean_object*)&lp_LeanReceipts_off12___closed__111_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__112_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__111_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__112 = (const lean_object*)&lp_LeanReceipts_off12___closed__112_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__113_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__112_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__113 = (const lean_object*)&lp_LeanReceipts_off12___closed__113_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__114_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__113_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__114 = (const lean_object*)&lp_LeanReceipts_off12___closed__114_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__115_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__0_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__115 = (const lean_object*)&lp_LeanReceipts_off12___closed__115_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__116_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__115_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__116 = (const lean_object*)&lp_LeanReceipts_off12___closed__116_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__117_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__116_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__117 = (const lean_object*)&lp_LeanReceipts_off12___closed__117_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__118_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__117_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__118 = (const lean_object*)&lp_LeanReceipts_off12___closed__118_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__119_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__118_value),((lean_object*)&lp_LeanReceipts_off12___closed__103_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__119 = (const lean_object*)&lp_LeanReceipts_off12___closed__119_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__120_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__114_value),((lean_object*)&lp_LeanReceipts_off12___closed__119_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__120 = (const lean_object*)&lp_LeanReceipts_off12___closed__120_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__121_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__107_value),((lean_object*)&lp_LeanReceipts_off12___closed__120_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__121 = (const lean_object*)&lp_LeanReceipts_off12___closed__121_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__122_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__105_value),((lean_object*)&lp_LeanReceipts_off12___closed__121_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__122 = (const lean_object*)&lp_LeanReceipts_off12___closed__122_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__123_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_wpts12___closed__5_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__123 = (const lean_object*)&lp_LeanReceipts_off12___closed__123_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__124_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__22_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__124 = (const lean_object*)&lp_LeanReceipts_off12___closed__124_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__125_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__124_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__125 = (const lean_object*)&lp_LeanReceipts_off12___closed__125_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__126_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__28_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__126 = (const lean_object*)&lp_LeanReceipts_off12___closed__126_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__127_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__126_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__127 = (const lean_object*)&lp_LeanReceipts_off12___closed__127_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__128_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__73_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__128 = (const lean_object*)&lp_LeanReceipts_off12___closed__128_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__129_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LeanReceipts_off12___closed__128_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__129 = (const lean_object*)&lp_LeanReceipts_off12___closed__129_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__130_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__129_value),((lean_object*)&lp_LeanReceipts_off12___closed__122_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__130 = (const lean_object*)&lp_LeanReceipts_off12___closed__130_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__131_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__127_value),((lean_object*)&lp_LeanReceipts_off12___closed__130_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__131 = (const lean_object*)&lp_LeanReceipts_off12___closed__131_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__132_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__125_value),((lean_object*)&lp_LeanReceipts_off12___closed__131_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__132 = (const lean_object*)&lp_LeanReceipts_off12___closed__132_value;
static const lean_ctor_object lp_LeanReceipts_off12___closed__133_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LeanReceipts_off12___closed__123_value),((lean_object*)&lp_LeanReceipts_off12___closed__132_value)}};
static const lean_object* lp_LeanReceipts_off12___closed__133 = (const lean_object*)&lp_LeanReceipts_off12___closed__133_value;
LEAN_EXPORT const lean_object* lp_LeanReceipts_off12 = (const lean_object*)&lp_LeanReceipts_off12___closed__133_value;
static lean_once_cell_t lp_LeanReceipts_A12w___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_A12w___closed__0;
LEAN_EXPORT lean_object* lp_LeanReceipts_A12w;
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00load12_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00load12_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_LeanReceipts_load12___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LeanReceipts_load12___closed__0;
LEAN_EXPORT lean_object* lp_LeanReceipts_load12(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_load12___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_any___at___00wCheck12_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_any___at___00wCheck12_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_wCheck12(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_wCheck12___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_allW12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_allW12___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = lp_LeanReceipts_Form_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 3:
{
lean_object* v_f_7_; lean_object* v___x_8_; 
v_f_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_f_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_f_7_);
return v___x_8_;
}
case 4:
{
lean_object* v_f_9_; lean_object* v_g_10_; lean_object* v___x_11_; 
v_f_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_f_9_);
v_g_10_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_g_10_);
lean_dec_ref_known(v_t_5_, 2);
v___x_11_ = lean_apply_2(v_k_6_, v_f_9_, v_g_10_);
return v___x_11_;
}
case 5:
{
lean_object* v_f_12_; lean_object* v_g_13_; lean_object* v___x_14_; 
v_f_12_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_f_12_);
v_g_13_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_g_13_);
lean_dec_ref_known(v_t_5_, 2);
v___x_14_ = lean_apply_2(v_k_6_, v_f_12_, v_g_13_);
return v___x_14_;
}
default: 
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorElim(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_17_, v_k_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_ctorElim___boxed(lean_object* v_motive_21_, lean_object* v_ctorIdx_22_, lean_object* v_t_23_, lean_object* v_h_24_, lean_object* v_k_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = lp_LeanReceipts_Form_ctorElim(v_motive_21_, v_ctorIdx_22_, v_t_23_, v_h_24_, v_k_25_);
lean_dec(v_ctorIdx_22_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_fls_elim___redArg(lean_object* v_t_27_, lean_object* v_fls_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_27_, v_fls_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_fls_elim(lean_object* v_motive_30_, lean_object* v_t_31_, lean_object* v_h_32_, lean_object* v_fls_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_31_, v_fls_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_va_elim___redArg(lean_object* v_t_35_, lean_object* v_va_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_35_, v_va_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_va_elim(lean_object* v_motive_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_va_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_39_, v_va_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_vb_elim___redArg(lean_object* v_t_43_, lean_object* v_vb_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_43_, v_vb_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_vb_elim(lean_object* v_motive_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_vb_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_47_, v_vb_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_neg_elim___redArg(lean_object* v_t_51_, lean_object* v_neg_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_51_, v_neg_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_neg_elim(lean_object* v_motive_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_neg_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_55_, v_neg_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_conj_elim___redArg(lean_object* v_t_59_, lean_object* v_conj_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_59_, v_conj_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_conj_elim(lean_object* v_motive_62_, lean_object* v_t_63_, lean_object* v_h_64_, lean_object* v_conj_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_63_, v_conj_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_disj_elim___redArg(lean_object* v_t_67_, lean_object* v_disj_68_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_67_, v_disj_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Form_disj_elim(lean_object* v_motive_70_, lean_object* v_t_71_, lean_object* v_h_72_, lean_object* v_disj_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lp_LeanReceipts_Form_ctorElim___redArg(v_t_71_, v_disj_73_);
return v___x_74_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_evalF(lean_object* v_x_75_, uint8_t v_x_76_, uint8_t v_x_77_){
_start:
{
switch(lean_obj_tag(v_x_75_))
{
case 0:
{
uint8_t v___x_78_; 
v___x_78_ = 0;
return v___x_78_;
}
case 1:
{
return v_x_76_;
}
case 2:
{
return v_x_77_;
}
case 3:
{
lean_object* v_f_79_; uint8_t v___x_80_; 
v_f_79_ = lean_ctor_get(v_x_75_, 0);
v___x_80_ = lp_LeanReceipts_evalF(v_f_79_, v_x_76_, v_x_77_);
if (v___x_80_ == 0)
{
uint8_t v___x_81_; 
v___x_81_ = 1;
return v___x_81_;
}
else
{
uint8_t v___x_82_; 
v___x_82_ = 0;
return v___x_82_;
}
}
case 4:
{
lean_object* v_f_83_; lean_object* v_g_84_; uint8_t v___x_85_; 
v_f_83_ = lean_ctor_get(v_x_75_, 0);
v_g_84_ = lean_ctor_get(v_x_75_, 1);
v___x_85_ = lp_LeanReceipts_evalF(v_f_83_, v_x_76_, v_x_77_);
if (v___x_85_ == 0)
{
return v___x_85_;
}
else
{
v_x_75_ = v_g_84_;
goto _start;
}
}
default: 
{
lean_object* v_f_87_; lean_object* v_g_88_; uint8_t v___x_89_; 
v_f_87_ = lean_ctor_get(v_x_75_, 0);
v_g_88_ = lean_ctor_get(v_x_75_, 1);
v___x_89_ = lp_LeanReceipts_evalF(v_f_87_, v_x_76_, v_x_77_);
if (v___x_89_ == 0)
{
v_x_75_ = v_g_88_;
goto _start;
}
else
{
return v___x_89_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_evalF___boxed(lean_object* v_x_91_, lean_object* v_x_92_, lean_object* v_x_93_){
_start:
{
uint8_t v_x_83__boxed_94_; uint8_t v_x_84__boxed_95_; uint8_t v_res_96_; lean_object* v_r_97_; 
v_x_83__boxed_94_ = lean_unbox(v_x_92_);
v_x_84__boxed_95_ = lean_unbox(v_x_93_);
v_res_96_ = lp_LeanReceipts_evalF(v_x_91_, v_x_83__boxed_94_, v_x_84__boxed_95_);
lean_dec(v_x_91_);
v_r_97_ = lean_box(v_res_96_);
return v_r_97_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_satF(lean_object* v_f_98_){
_start:
{
uint8_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 0;
v___x_100_ = lp_LeanReceipts_evalF(v_f_98_, v___x_99_, v___x_99_);
if (v___x_100_ == 0)
{
uint8_t v___x_101_; uint8_t v___x_102_; 
v___x_101_ = 1;
v___x_102_ = lp_LeanReceipts_evalF(v_f_98_, v___x_100_, v___x_101_);
if (v___x_102_ == 0)
{
uint8_t v___x_103_; 
v___x_103_ = lp_LeanReceipts_evalF(v_f_98_, v___x_101_, v___x_102_);
if (v___x_103_ == 0)
{
uint8_t v___x_104_; 
v___x_104_ = lp_LeanReceipts_evalF(v_f_98_, v___x_101_, v___x_101_);
return v___x_104_;
}
else
{
return v___x_103_;
}
}
else
{
return v___x_102_;
}
}
else
{
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_satF___boxed(lean_object* v_f_105_){
_start:
{
uint8_t v_res_106_; lean_object* v_r_107_; 
v_res_106_ = lp_LeanReceipts_satF(v_f_105_);
lean_dec(v_f_105_);
v_r_107_ = lean_box(v_res_106_);
return v_r_107_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLenF(lean_object* v_x_123_, lean_object* v_x_124_){
_start:
{
lean_object* v_zero_125_; uint8_t v_isZero_126_; 
v_zero_125_ = lean_unsigned_to_nat(0u);
v_isZero_126_ = lean_nat_dec_eq(v_x_123_, v_zero_125_);
if (v_isZero_126_ == 1)
{
lean_object* v___x_127_; 
v___x_127_ = lean_box(0);
return v___x_127_;
}
else
{
if (lean_obj_tag(v_x_124_) == 1)
{
lean_object* v_head_128_; uint8_t v___x_129_; 
v_head_128_ = lean_ctor_get(v_x_124_, 0);
v___x_129_ = lean_unbox(v_head_128_);
if (v___x_129_ == 0)
{
lean_object* v_tail_130_; 
v_tail_130_ = lean_ctor_get(v_x_124_, 1);
if (lean_obj_tag(v_tail_130_) == 1)
{
lean_object* v_head_131_; uint8_t v___x_132_; 
v_head_131_ = lean_ctor_get(v_tail_130_, 0);
v___x_132_ = lean_unbox(v_head_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; 
v___x_133_ = ((lean_object*)(lp_LeanReceipts_parseLenF___closed__1));
return v___x_133_;
}
else
{
lean_object* v_tail_134_; 
v_tail_134_ = lean_ctor_get(v_tail_130_, 1);
if (lean_obj_tag(v_tail_134_) == 1)
{
lean_object* v_head_135_; uint8_t v___x_136_; 
v_head_135_ = lean_ctor_get(v_tail_134_, 0);
v___x_136_ = lean_unbox(v_head_135_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; 
v___x_137_ = ((lean_object*)(lp_LeanReceipts_parseLenF___closed__3));
return v___x_137_;
}
else
{
lean_object* v___x_138_; 
v___x_138_ = ((lean_object*)(lp_LeanReceipts_parseLenF___closed__5));
return v___x_138_;
}
}
else
{
lean_object* v___x_139_; 
v___x_139_ = lean_box(0);
return v___x_139_;
}
}
}
else
{
lean_object* v___x_140_; 
v___x_140_ = lean_box(0);
return v___x_140_;
}
}
else
{
lean_object* v_tail_141_; 
v_tail_141_ = lean_ctor_get(v_x_124_, 1);
if (lean_obj_tag(v_tail_141_) == 1)
{
lean_object* v_head_142_; lean_object* v_tail_143_; lean_object* v_one_144_; lean_object* v_n_145_; uint8_t v___x_146_; 
v_head_142_ = lean_ctor_get(v_tail_141_, 0);
v_tail_143_ = lean_ctor_get(v_tail_141_, 1);
v_one_144_ = lean_unsigned_to_nat(1u);
v_n_145_ = lean_nat_sub(v_x_123_, v_one_144_);
v___x_146_ = lean_unbox(v_head_142_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; 
v___x_147_ = lp_LeanReceipts_parseLenF(v_n_145_, v_tail_143_);
lean_dec(v_n_145_);
if (lean_obj_tag(v___x_147_) == 0)
{
return v___x_147_;
}
else
{
lean_object* v_val_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_167_; 
v_val_148_ = lean_ctor_get(v___x_147_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_147_);
if (v_isSharedCheck_167_ == 0)
{
v___x_150_ = v___x_147_;
v_isShared_151_ = v_isSharedCheck_167_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_val_148_);
lean_dec(v___x_147_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_167_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_fst_152_; lean_object* v_snd_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_166_; 
v_fst_152_ = lean_ctor_get(v_val_148_, 0);
v_snd_153_ = lean_ctor_get(v_val_148_, 1);
v_isSharedCheck_166_ = !lean_is_exclusive(v_val_148_);
if (v_isSharedCheck_166_ == 0)
{
v___x_155_ = v_val_148_;
v_isShared_156_ = v_isSharedCheck_166_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_snd_153_);
lean_inc(v_fst_152_);
lean_dec(v_val_148_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_166_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_161_; 
v___x_157_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_157_, 0, v_fst_152_);
v___x_158_ = lean_unsigned_to_nat(2u);
v___x_159_ = lean_nat_add(v_snd_153_, v___x_158_);
lean_dec(v_snd_153_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v___x_159_);
lean_ctor_set(v___x_155_, 0, v___x_157_);
v___x_161_ = v___x_155_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v___x_159_);
v___x_161_ = v_reuseFailAlloc_165_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_163_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_161_);
v___x_163_ = v___x_150_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_tail_143_) == 1)
{
lean_object* v_head_168_; uint8_t v___x_169_; 
v_head_168_ = lean_ctor_get(v_tail_143_, 0);
v___x_169_ = lean_unbox(v_head_168_);
if (v___x_169_ == 0)
{
lean_object* v_tail_170_; lean_object* v___x_171_; 
v_tail_170_ = lean_ctor_get(v_tail_143_, 1);
v___x_171_ = lp_LeanReceipts_parseLenF(v_n_145_, v_tail_170_);
if (lean_obj_tag(v___x_171_) == 0)
{
lean_dec(v_n_145_);
return v___x_171_;
}
else
{
lean_object* v_val_172_; lean_object* v_fst_173_; lean_object* v_snd_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_203_; 
v_val_172_ = lean_ctor_get(v___x_171_, 0);
lean_inc(v_val_172_);
lean_dec_ref_known(v___x_171_, 1);
v_fst_173_ = lean_ctor_get(v_val_172_, 0);
v_snd_174_ = lean_ctor_get(v_val_172_, 1);
v_isSharedCheck_203_ = !lean_is_exclusive(v_val_172_);
if (v_isSharedCheck_203_ == 0)
{
v___x_176_ = v_val_172_;
v_isShared_177_ = v_isSharedCheck_203_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_snd_174_);
lean_inc(v_fst_173_);
lean_dec(v_val_172_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_203_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_178_; lean_object* v___x_179_; 
lean_inc(v_snd_174_);
v___x_178_ = l_List_drop___redArg(v_snd_174_, v_tail_170_);
v___x_179_ = lp_LeanReceipts_parseLenF(v_n_145_, v___x_178_);
lean_dec(v___x_178_);
lean_dec(v_n_145_);
if (lean_obj_tag(v___x_179_) == 0)
{
lean_del_object(v___x_176_);
lean_dec(v_snd_174_);
lean_dec(v_fst_173_);
return v___x_179_;
}
else
{
lean_object* v_val_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_202_; 
v_val_180_ = lean_ctor_get(v___x_179_, 0);
v_isSharedCheck_202_ = !lean_is_exclusive(v___x_179_);
if (v_isSharedCheck_202_ == 0)
{
v___x_182_ = v___x_179_;
v_isShared_183_ = v_isSharedCheck_202_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_val_180_);
lean_dec(v___x_179_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_202_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v_fst_184_; lean_object* v_snd_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_201_; 
v_fst_184_ = lean_ctor_get(v_val_180_, 0);
v_snd_185_ = lean_ctor_get(v_val_180_, 1);
v_isSharedCheck_201_ = !lean_is_exclusive(v_val_180_);
if (v_isSharedCheck_201_ == 0)
{
v___x_187_ = v_val_180_;
v_isShared_188_ = v_isSharedCheck_201_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_snd_185_);
lean_inc(v_fst_184_);
lean_dec(v_val_180_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_201_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set_tag(v___x_176_, 4);
lean_ctor_set(v___x_176_, 1, v_fst_184_);
v___x_190_ = v___x_176_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_fst_173_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_fst_184_);
v___x_190_ = v_reuseFailAlloc_200_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_195_; 
v___x_191_ = lean_nat_add(v_snd_174_, v_snd_185_);
lean_dec(v_snd_185_);
lean_dec(v_snd_174_);
v___x_192_ = lean_unsigned_to_nat(3u);
v___x_193_ = lean_nat_add(v___x_191_, v___x_192_);
lean_dec(v___x_191_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___x_193_);
lean_ctor_set(v___x_187_, 0, v___x_190_);
v___x_195_ = v___x_187_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_190_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v___x_193_);
v___x_195_ = v_reuseFailAlloc_199_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_object* v___x_197_; 
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_195_);
v___x_197_ = v___x_182_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___x_195_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v_tail_204_; lean_object* v___x_205_; 
v_tail_204_ = lean_ctor_get(v_tail_143_, 1);
v___x_205_ = lp_LeanReceipts_parseLenF(v_n_145_, v_tail_204_);
if (lean_obj_tag(v___x_205_) == 0)
{
lean_dec(v_n_145_);
return v___x_205_;
}
else
{
lean_object* v_val_206_; lean_object* v_fst_207_; lean_object* v_snd_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_237_; 
v_val_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_val_206_);
lean_dec_ref_known(v___x_205_, 1);
v_fst_207_ = lean_ctor_get(v_val_206_, 0);
v_snd_208_ = lean_ctor_get(v_val_206_, 1);
v_isSharedCheck_237_ = !lean_is_exclusive(v_val_206_);
if (v_isSharedCheck_237_ == 0)
{
v___x_210_ = v_val_206_;
v_isShared_211_ = v_isSharedCheck_237_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_snd_208_);
lean_inc(v_fst_207_);
lean_dec(v_val_206_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_237_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
lean_inc(v_snd_208_);
v___x_212_ = l_List_drop___redArg(v_snd_208_, v_tail_204_);
v___x_213_ = lp_LeanReceipts_parseLenF(v_n_145_, v___x_212_);
lean_dec(v___x_212_);
lean_dec(v_n_145_);
if (lean_obj_tag(v___x_213_) == 0)
{
lean_del_object(v___x_210_);
lean_dec(v_snd_208_);
lean_dec(v_fst_207_);
return v___x_213_;
}
else
{
lean_object* v_val_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_236_; 
v_val_214_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_236_ == 0)
{
v___x_216_ = v___x_213_;
v_isShared_217_ = v_isSharedCheck_236_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_val_214_);
lean_dec(v___x_213_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_236_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v_fst_218_; lean_object* v_snd_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_235_; 
v_fst_218_ = lean_ctor_get(v_val_214_, 0);
v_snd_219_ = lean_ctor_get(v_val_214_, 1);
v_isSharedCheck_235_ = !lean_is_exclusive(v_val_214_);
if (v_isSharedCheck_235_ == 0)
{
v___x_221_ = v_val_214_;
v_isShared_222_ = v_isSharedCheck_235_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_snd_219_);
lean_inc(v_fst_218_);
lean_dec(v_val_214_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_235_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_224_; 
if (v_isShared_211_ == 0)
{
lean_ctor_set_tag(v___x_210_, 5);
lean_ctor_set(v___x_210_, 1, v_fst_218_);
v___x_224_ = v___x_210_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_fst_207_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_fst_218_);
v___x_224_ = v_reuseFailAlloc_234_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_225_ = lean_nat_add(v_snd_208_, v_snd_219_);
lean_dec(v_snd_219_);
lean_dec(v_snd_208_);
v___x_226_ = lean_unsigned_to_nat(3u);
v___x_227_ = lean_nat_add(v___x_225_, v___x_226_);
lean_dec(v___x_225_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_227_);
lean_ctor_set(v___x_221_, 0, v___x_224_);
v___x_229_ = v___x_221_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v___x_227_);
v___x_229_ = v_reuseFailAlloc_233_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_231_; 
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_229_);
v___x_231_ = v___x_216_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_229_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_238_; 
lean_dec(v_n_145_);
v___x_238_ = lean_box(0);
return v___x_238_;
}
}
}
else
{
lean_object* v___x_239_; 
v___x_239_ = lean_box(0);
return v___x_239_;
}
}
}
else
{
lean_object* v___x_240_; 
v___x_240_ = lean_box(0);
return v___x_240_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLenF___boxed(lean_object* v_x_241_, lean_object* v_x_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = lp_LeanReceipts_parseLenF(v_x_241_, v_x_242_);
lean_dec(v_x_242_);
lean_dec(v_x_241_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLen(lean_object* v_s_244_){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = l_List_lengthTR___redArg(v_s_244_);
v___x_246_ = lp_LeanReceipts_parseLenF(v___x_245_, v_s_244_);
lean_dec(v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_parseLen___boxed(lean_object* v_s_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = lp_LeanReceipts_parseLen(v_s_247_);
lean_dec(v_s_247_);
return v_res_248_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_satOfBits(lean_object* v_s_249_){
_start:
{
lean_object* v___x_250_; 
v___x_250_ = lp_LeanReceipts_parseLen(v_s_249_);
if (lean_obj_tag(v___x_250_) == 0)
{
uint8_t v___x_251_; 
v___x_251_ = 0;
return v___x_251_;
}
else
{
lean_object* v_val_252_; lean_object* v_fst_253_; uint8_t v___x_254_; 
v_val_252_ = lean_ctor_get(v___x_250_, 0);
lean_inc(v_val_252_);
lean_dec_ref_known(v___x_250_, 1);
v_fst_253_ = lean_ctor_get(v_val_252_, 0);
lean_inc(v_fst_253_);
lean_dec(v_val_252_);
v___x_254_ = lp_LeanReceipts_satF(v_fst_253_);
lean_dec(v_fst_253_);
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_satOfBits___boxed(lean_object* v_s_255_){
_start:
{
uint8_t v_res_256_; lean_object* v_r_257_; 
v_res_256_ = lp_LeanReceipts_satOfBits(v_s_255_);
lean_dec(v_s_255_);
v_r_257_ = lean_box(v_res_256_);
return v_r_257_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_mapTR_loop___at___00bitsOf_spec__0(lean_object* v_width_258_, lean_object* v_n_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
if (lean_obj_tag(v_a_260_) == 0)
{
lean_object* v___x_262_; 
v___x_262_ = l_List_reverse___redArg(v_a_261_);
return v___x_262_;
}
else
{
lean_object* v_head_263_; lean_object* v_tail_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_281_; 
v_head_263_ = lean_ctor_get(v_a_260_, 0);
v_tail_264_ = lean_ctor_get(v_a_260_, 1);
v_isSharedCheck_281_ = !lean_is_exclusive(v_a_260_);
if (v_isSharedCheck_281_ == 0)
{
v___x_266_ = v_a_260_;
v_isShared_267_ = v_isSharedCheck_281_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_tail_264_);
lean_inc(v_head_263_);
lean_dec(v_a_260_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_281_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; lean_object* v___x_276_; lean_object* v___x_278_; 
v___x_268_ = lean_unsigned_to_nat(2u);
v___x_269_ = lean_unsigned_to_nat(1u);
v___x_270_ = lean_nat_sub(v_width_258_, v___x_269_);
v___x_271_ = lean_nat_sub(v___x_270_, v_head_263_);
lean_dec(v_head_263_);
lean_dec(v___x_270_);
v___x_272_ = lean_nat_pow(v___x_268_, v___x_271_);
lean_dec(v___x_271_);
v___x_273_ = lean_nat_div(v_n_259_, v___x_272_);
lean_dec(v___x_272_);
v___x_274_ = lean_nat_mod(v___x_273_, v___x_268_);
lean_dec(v___x_273_);
v___x_275_ = lean_nat_dec_eq(v___x_274_, v___x_269_);
lean_dec(v___x_274_);
v___x_276_ = lean_box(v___x_275_);
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 1, v_a_261_);
lean_ctor_set(v___x_266_, 0, v___x_276_);
v___x_278_ = v___x_266_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_a_261_);
v___x_278_ = v_reuseFailAlloc_280_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
v_a_260_ = v_tail_264_;
v_a_261_ = v___x_278_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_mapTR_loop___at___00bitsOf_spec__0___boxed(lean_object* v_width_282_, lean_object* v_n_283_, lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = lp_LeanReceipts_List_mapTR_loop___at___00bitsOf_spec__0(v_width_282_, v_n_283_, v_a_284_, v_a_285_);
lean_dec(v_n_283_);
lean_dec(v_width_282_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_bitsOf(lean_object* v_width_287_, lean_object* v_n_288_){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
lean_inc(v_width_287_);
v___x_289_ = l_List_range(v_width_287_);
v___x_290_ = lean_box(0);
v___x_291_ = lp_LeanReceipts_List_mapTR_loop___at___00bitsOf_spec__0(v_width_287_, v_n_288_, v___x_289_, v___x_290_);
lean_dec(v_width_287_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_bitsOf___boxed(lean_object* v_width_292_, lean_object* v_n_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = lp_LeanReceipts_bitsOf(v_width_292_, v_n_293_);
lean_dec(v_n_293_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_zeros(lean_object* v_n_295_){
_start:
{
uint8_t v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = 0;
v___x_297_ = lean_box(v___x_296_);
v___x_298_ = l_List_replicateTR___redArg(v_n_295_, v___x_297_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorIdx___impl(uint8_t v_x_299_){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_300_ = lean_box(v_x_299_);
v___x_301_ = lean_obj_tag_nat(v___x_300_);
lean_dec(v___x_300_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorIdx___impl___boxed(lean_object* v_x_302_){
_start:
{
uint8_t v_x_4__boxed_303_; lean_object* v_res_304_; 
v_x_4__boxed_303_ = lean_unbox(v_x_302_);
v_res_304_ = lp_LeanReceipts_Lit_ctorIdx___impl(v_x_4__boxed_303_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim___redArg(lean_object* v_k_305_){
_start:
{
lean_inc(v_k_305_);
return v_k_305_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim___redArg___boxed(lean_object* v_k_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = lp_LeanReceipts_Lit_ctorElim___redArg(v_k_306_);
lean_dec(v_k_306_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim(lean_object* v_motive_308_, lean_object* v_ctorIdx_309_, uint8_t v_t_310_, lean_object* v_h_311_, lean_object* v_k_312_){
_start:
{
lean_inc(v_k_312_);
return v_k_312_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_ctorElim___boxed(lean_object* v_motive_313_, lean_object* v_ctorIdx_314_, lean_object* v_t_315_, lean_object* v_h_316_, lean_object* v_k_317_){
_start:
{
uint8_t v_t_boxed_318_; lean_object* v_res_319_; 
v_t_boxed_318_ = lean_unbox(v_t_315_);
v_res_319_ = lp_LeanReceipts_Lit_ctorElim(v_motive_313_, v_ctorIdx_314_, v_t_boxed_318_, v_h_316_, v_k_317_);
lean_dec(v_k_317_);
lean_dec(v_ctorIdx_314_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim___redArg(lean_object* v_zero_320_){
_start:
{
lean_inc(v_zero_320_);
return v_zero_320_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim___redArg___boxed(lean_object* v_zero_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = lp_LeanReceipts_Lit_zero_elim___redArg(v_zero_321_);
lean_dec(v_zero_321_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim(lean_object* v_motive_323_, uint8_t v_t_324_, lean_object* v_h_325_, lean_object* v_zero_326_){
_start:
{
lean_inc(v_zero_326_);
return v_zero_326_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_zero_elim___boxed(lean_object* v_motive_327_, lean_object* v_t_328_, lean_object* v_h_329_, lean_object* v_zero_330_){
_start:
{
uint8_t v_t_boxed_331_; lean_object* v_res_332_; 
v_t_boxed_331_ = lean_unbox(v_t_328_);
v_res_332_ = lp_LeanReceipts_Lit_zero_elim(v_motive_327_, v_t_boxed_331_, v_h_329_, v_zero_330_);
lean_dec(v_zero_330_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim___redArg(lean_object* v_one_333_){
_start:
{
lean_inc(v_one_333_);
return v_one_333_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim___redArg___boxed(lean_object* v_one_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = lp_LeanReceipts_Lit_one_elim___redArg(v_one_334_);
lean_dec(v_one_334_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim(lean_object* v_motive_336_, uint8_t v_t_337_, lean_object* v_h_338_, lean_object* v_one_339_){
_start:
{
lean_inc(v_one_339_);
return v_one_339_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_one_elim___boxed(lean_object* v_motive_340_, lean_object* v_t_341_, lean_object* v_h_342_, lean_object* v_one_343_){
_start:
{
uint8_t v_t_boxed_344_; lean_object* v_res_345_; 
v_t_boxed_344_ = lean_unbox(v_t_341_);
v_res_345_ = lp_LeanReceipts_Lit_one_elim(v_motive_340_, v_t_boxed_344_, v_h_342_, v_one_343_);
lean_dec(v_one_343_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim___redArg(lean_object* v_any_346_){
_start:
{
lean_inc(v_any_346_);
return v_any_346_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim___redArg___boxed(lean_object* v_any_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = lp_LeanReceipts_Lit_any_elim___redArg(v_any_347_);
lean_dec(v_any_347_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim(lean_object* v_motive_349_, uint8_t v_t_350_, lean_object* v_h_351_, lean_object* v_any_352_){
_start:
{
lean_inc(v_any_352_);
return v_any_352_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Lit_any_elim___boxed(lean_object* v_motive_353_, lean_object* v_t_354_, lean_object* v_h_355_, lean_object* v_any_356_){
_start:
{
uint8_t v_t_boxed_357_; lean_object* v_res_358_; 
v_t_boxed_357_ = lean_unbox(v_t_354_);
v_res_358_ = lp_LeanReceipts_Lit_any_elim(v_motive_353_, v_t_boxed_357_, v_h_355_, v_any_356_);
lean_dec(v_any_356_);
return v_res_358_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_litSat(uint8_t v_x_359_, uint8_t v_x_360_){
_start:
{
switch(v_x_359_)
{
case 0:
{
if (v_x_360_ == 0)
{
uint8_t v___x_361_; 
v___x_361_ = 1;
return v___x_361_;
}
else
{
uint8_t v___x_362_; 
v___x_362_ = 0;
return v___x_362_;
}
}
case 1:
{
return v_x_360_;
}
default: 
{
uint8_t v___x_363_; 
v___x_363_ = 1;
return v___x_363_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_litSat___boxed(lean_object* v_x_364_, lean_object* v_x_365_){
_start:
{
uint8_t v_x_37__boxed_366_; uint8_t v_x_38__boxed_367_; uint8_t v_res_368_; lean_object* v_r_369_; 
v_x_37__boxed_366_ = lean_unbox(v_x_364_);
v_x_38__boxed_367_ = lean_unbox(v_x_365_);
v_res_368_ = lp_LeanReceipts_litSat(v_x_37__boxed_366_, v_x_38__boxed_367_);
v_r_369_ = lean_box(v_res_368_);
return v_r_369_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_termSat(lean_object* v_x_370_, lean_object* v_x_371_){
_start:
{
if (lean_obj_tag(v_x_370_) == 0)
{
if (lean_obj_tag(v_x_371_) == 0)
{
uint8_t v___x_372_; 
v___x_372_ = 1;
return v___x_372_;
}
else
{
uint8_t v___x_373_; 
v___x_373_ = 0;
return v___x_373_;
}
}
else
{
if (lean_obj_tag(v_x_371_) == 1)
{
lean_object* v_head_374_; lean_object* v_tail_375_; lean_object* v_head_376_; lean_object* v_tail_377_; uint8_t v___x_378_; uint8_t v___x_379_; uint8_t v___x_380_; 
v_head_374_ = lean_ctor_get(v_x_370_, 0);
v_tail_375_ = lean_ctor_get(v_x_370_, 1);
v_head_376_ = lean_ctor_get(v_x_371_, 0);
v_tail_377_ = lean_ctor_get(v_x_371_, 1);
v___x_378_ = lean_unbox(v_head_374_);
v___x_379_ = lean_unbox(v_head_376_);
v___x_380_ = lp_LeanReceipts_litSat(v___x_378_, v___x_379_);
if (v___x_380_ == 0)
{
return v___x_380_;
}
else
{
v_x_370_ = v_tail_375_;
v_x_371_ = v_tail_377_;
goto _start;
}
}
else
{
uint8_t v___x_382_; 
v___x_382_ = 0;
return v___x_382_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_termSat___boxed(lean_object* v_x_383_, lean_object* v_x_384_){
_start:
{
uint8_t v_res_385_; lean_object* v_r_386_; 
v_res_385_ = lp_LeanReceipts_termSat(v_x_383_, v_x_384_);
lean_dec(v_x_384_);
lean_dec(v_x_383_);
v_r_386_ = lean_box(v_res_385_);
return v_r_386_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_any___at___00dnfVal_spec__0(lean_object* v_s_387_, lean_object* v_x_388_){
_start:
{
if (lean_obj_tag(v_x_388_) == 0)
{
uint8_t v___x_389_; 
v___x_389_ = 0;
return v___x_389_;
}
else
{
lean_object* v_head_390_; lean_object* v_tail_391_; uint8_t v___x_392_; 
v_head_390_ = lean_ctor_get(v_x_388_, 0);
v_tail_391_ = lean_ctor_get(v_x_388_, 1);
v___x_392_ = lp_LeanReceipts_termSat(v_head_390_, v_s_387_);
if (v___x_392_ == 0)
{
v_x_388_ = v_tail_391_;
goto _start;
}
else
{
return v___x_392_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_any___at___00dnfVal_spec__0___boxed(lean_object* v_s_394_, lean_object* v_x_395_){
_start:
{
uint8_t v_res_396_; lean_object* v_r_397_; 
v_res_396_ = lp_LeanReceipts_List_any___at___00dnfVal_spec__0(v_s_394_, v_x_395_);
lean_dec(v_x_395_);
lean_dec(v_s_394_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_dnfVal(lean_object* v_terms_398_, lean_object* v_s_399_){
_start:
{
uint8_t v___x_400_; 
v___x_400_ = lp_LeanReceipts_List_any___at___00dnfVal_spec__0(v_s_399_, v_terms_398_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_dnfVal___boxed(lean_object* v_terms_401_, lean_object* v_s_402_){
_start:
{
uint8_t v_res_403_; lean_object* v_r_404_; 
v_res_403_ = lp_LeanReceipts_dnfVal(v_terms_401_, v_s_402_);
lean_dec(v_s_402_);
lean_dec(v_terms_401_);
v_r_404_ = lean_box(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00subcubes_spec__0(lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
if (lean_obj_tag(v_a_405_) == 0)
{
lean_object* v___x_407_; 
v___x_407_ = lean_array_to_list(v_a_406_);
return v___x_407_;
}
else
{
lean_object* v_head_408_; lean_object* v_tail_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_430_; 
v_head_408_ = lean_ctor_get(v_a_405_, 0);
v_tail_409_ = lean_ctor_get(v_a_405_, 1);
v_isSharedCheck_430_ = !lean_is_exclusive(v_a_405_);
if (v_isSharedCheck_430_ == 0)
{
v___x_411_ = v_a_405_;
v_isShared_412_ = v_isSharedCheck_430_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_tail_409_);
lean_inc(v_head_408_);
lean_dec(v_a_405_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_430_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
uint8_t v___x_413_; lean_object* v___x_414_; lean_object* v___x_416_; 
v___x_413_ = 0;
v___x_414_ = lean_box(v___x_413_);
lean_inc(v_head_408_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 1, v_head_408_);
lean_ctor_set(v___x_411_, 0, v___x_414_);
v___x_416_ = v___x_411_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_414_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_head_408_);
v___x_416_ = v_reuseFailAlloc_429_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
uint8_t v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_417_ = 1;
v___x_418_ = lean_box(v___x_417_);
lean_inc(v_head_408_);
v___x_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
lean_ctor_set(v___x_419_, 1, v_head_408_);
v___x_420_ = 2;
v___x_421_ = lean_box(v___x_420_);
v___x_422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
lean_ctor_set(v___x_422_, 1, v_head_408_);
v___x_423_ = lean_box(0);
v___x_424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_422_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v___x_425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_419_);
lean_ctor_set(v___x_425_, 1, v___x_424_);
v___x_426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_416_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
v___x_427_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_406_, v___x_426_);
v_a_405_ = v_tail_409_;
v_a_406_ = v___x_427_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_subcubes(lean_object* v_x_435_){
_start:
{
lean_object* v_zero_436_; uint8_t v_isZero_437_; 
v_zero_436_ = lean_unsigned_to_nat(0u);
v_isZero_437_ = lean_nat_dec_eq(v_x_435_, v_zero_436_);
if (v_isZero_437_ == 1)
{
lean_object* v___x_438_; 
v___x_438_ = ((lean_object*)(lp_LeanReceipts_subcubes___closed__0));
return v___x_438_;
}
else
{
lean_object* v_one_439_; lean_object* v_n_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v_one_439_ = lean_unsigned_to_nat(1u);
v_n_440_ = lean_nat_sub(v_x_435_, v_one_439_);
v___x_441_ = lp_LeanReceipts_subcubes(v_n_440_);
lean_dec(v_n_440_);
v___x_442_ = ((lean_object*)(lp_LeanReceipts_subcubes___closed__1));
v___x_443_ = lp_LeanReceipts___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00subcubes_spec__0(v___x_441_, v___x_442_);
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_subcubes___boxed(lean_object* v_x_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = lp_LeanReceipts_subcubes(v_x_444_);
lean_dec(v_x_444_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_ptA(lean_object* v_n_450_){
_start:
{
uint8_t v___x_451_; uint8_t v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_451_ = 0;
v___x_452_ = 1;
v___x_453_ = lean_unsigned_to_nat(3u);
v___x_454_ = lean_nat_sub(v_n_450_, v___x_453_);
v___x_455_ = lean_box(v___x_451_);
v___x_456_ = l_List_replicateTR___redArg(v___x_454_, v___x_455_);
v___x_457_ = lean_box(v___x_452_);
v___x_458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
lean_ctor_set(v___x_458_, 1, v___x_456_);
v___x_459_ = lean_box(v___x_451_);
v___x_460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___x_458_);
v___x_461_ = ((lean_object*)(lp_LeanReceipts_ptA___closed__0));
v___x_462_ = l_List_appendTR___redArg(v___x_460_, v___x_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_ptA___boxed(lean_object* v_n_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = lp_LeanReceipts_ptA(v_n_463_);
lean_dec(v_n_463_);
return v_res_464_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_dnf7(lean_object* v_n_529_){
_start:
{
lean_object* v___x_530_; lean_object* v_s_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_530_ = lean_unsigned_to_nat(7u);
v_s_531_ = lp_LeanReceipts_bitsOf(v___x_530_, v_n_529_);
v___x_532_ = ((lean_object*)(lp_LeanReceipts_dnf7___closed__6));
v___x_533_ = lp_LeanReceipts_termSat(v___x_532_, v_s_531_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = ((lean_object*)(lp_LeanReceipts_dnf7___closed__9));
v___x_535_ = lp_LeanReceipts_termSat(v___x_534_, v_s_531_);
if (v___x_535_ == 0)
{
lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_536_ = ((lean_object*)(lp_LeanReceipts_dnf7___closed__15));
v___x_537_ = lp_LeanReceipts_termSat(v___x_536_, v_s_531_);
lean_dec(v_s_531_);
return v___x_537_;
}
else
{
lean_dec(v_s_531_);
return v___x_535_;
}
}
else
{
lean_dec(v_s_531_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_dnf7___boxed(lean_object* v_n_538_){
_start:
{
uint8_t v_res_539_; lean_object* v_r_540_; 
v_res_539_ = lp_LeanReceipts_dnf7(v_n_538_);
lean_dec(v_n_538_);
v_r_540_ = lean_box(v_res_539_);
return v_r_540_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check7_spec__0(lean_object* v_x_541_){
_start:
{
if (lean_obj_tag(v_x_541_) == 0)
{
uint8_t v___x_542_; 
v___x_542_ = 1;
return v___x_542_;
}
else
{
lean_object* v_head_543_; lean_object* v_tail_544_; uint8_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v_head_543_ = lean_ctor_get(v_x_541_, 0);
v_tail_544_ = lean_ctor_get(v_x_541_, 1);
v___x_545_ = lp_LeanReceipts_dnf7(v_head_543_);
v___x_546_ = lean_unsigned_to_nat(7u);
v___x_547_ = lp_LeanReceipts_bitsOf(v___x_546_, v_head_543_);
v___x_548_ = lp_LeanReceipts_satOfBits(v___x_547_);
lean_dec(v___x_547_);
if (v___x_548_ == 0)
{
if (v___x_545_ == 0)
{
v_x_541_ = v_tail_544_;
goto _start;
}
else
{
return v___x_548_;
}
}
else
{
if (v___x_545_ == 0)
{
return v___x_545_;
}
else
{
v_x_541_ = v_tail_544_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check7_spec__0___boxed(lean_object* v_x_551_){
_start:
{
uint8_t v_res_552_; lean_object* v_r_553_; 
v_res_552_ = lp_LeanReceipts_List_all___at___00check7_spec__0(v_x_551_);
lean_dec(v_x_551_);
v_r_553_ = lean_box(v_res_552_);
return v_r_553_;
}
}
static lean_object* _init_lp_LeanReceipts_check7___closed__0(void){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = lean_unsigned_to_nat(128u);
v___x_555_ = l_List_range(v___x_554_);
return v___x_555_;
}
}
static uint8_t _init_lp_LeanReceipts_check7___closed__1(void){
_start:
{
lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_556_ = lean_obj_once(&lp_LeanReceipts_check7___closed__0, &lp_LeanReceipts_check7___closed__0_once, _init_lp_LeanReceipts_check7___closed__0);
v___x_557_ = lp_LeanReceipts_List_all___at___00check7_spec__0(v___x_556_);
return v___x_557_;
}
}
static uint8_t _init_lp_LeanReceipts_check7(void){
_start:
{
uint8_t v___x_558_; 
v___x_558_ = lean_uint8_once(&lp_LeanReceipts_check7___closed__1, &lp_LeanReceipts_check7___closed__1_once, _init_lp_LeanReceipts_check7___closed__1);
return v___x_558_;
}
}
static lean_object* _init_lp_LeanReceipts_A8___closed__0(void){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_559_ = lean_unsigned_to_nat(64u);
v___x_560_ = lean_unsigned_to_nat(8u);
v___x_561_ = lp_LeanReceipts_bitsOf(v___x_560_, v___x_559_);
return v___x_561_;
}
}
static lean_object* _init_lp_LeanReceipts_A8___closed__1(void){
_start:
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_562_ = lean_unsigned_to_nat(0u);
v___x_563_ = lean_unsigned_to_nat(8u);
v___x_564_ = lp_LeanReceipts_bitsOf(v___x_563_, v___x_562_);
return v___x_564_;
}
}
static lean_object* _init_lp_LeanReceipts_A8___closed__2(void){
_start:
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_565_ = lean_unsigned_to_nat(128u);
v___x_566_ = lean_unsigned_to_nat(8u);
v___x_567_ = lp_LeanReceipts_bitsOf(v___x_566_, v___x_565_);
return v___x_567_;
}
}
static lean_object* _init_lp_LeanReceipts_A8___closed__3(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_568_ = lean_box(0);
v___x_569_ = lean_obj_once(&lp_LeanReceipts_A8___closed__2, &lp_LeanReceipts_A8___closed__2_once, _init_lp_LeanReceipts_A8___closed__2);
v___x_570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v___x_568_);
return v___x_570_;
}
}
static lean_object* _init_lp_LeanReceipts_A8___closed__4(void){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_571_ = lean_obj_once(&lp_LeanReceipts_A8___closed__3, &lp_LeanReceipts_A8___closed__3_once, _init_lp_LeanReceipts_A8___closed__3);
v___x_572_ = lean_obj_once(&lp_LeanReceipts_A8___closed__1, &lp_LeanReceipts_A8___closed__1_once, _init_lp_LeanReceipts_A8___closed__1);
v___x_573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_573_, 0, v___x_572_);
lean_ctor_set(v___x_573_, 1, v___x_571_);
return v___x_573_;
}
}
static lean_object* _init_lp_LeanReceipts_A8___closed__5(void){
_start:
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_574_ = lean_obj_once(&lp_LeanReceipts_A8___closed__4, &lp_LeanReceipts_A8___closed__4_once, _init_lp_LeanReceipts_A8___closed__4);
v___x_575_ = lean_obj_once(&lp_LeanReceipts_A8___closed__0, &lp_LeanReceipts_A8___closed__0_once, _init_lp_LeanReceipts_A8___closed__0);
v___x_576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
lean_ctor_set(v___x_576_, 1, v___x_574_);
return v___x_576_;
}
}
static lean_object* _init_lp_LeanReceipts_A8(void){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = lean_obj_once(&lp_LeanReceipts_A8___closed__5, &lp_LeanReceipts_A8___closed__5_once, _init_lp_LeanReceipts_A8___closed__5);
return v___x_577_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_any___at___00check8_spec__0(lean_object* v_p_578_, lean_object* v_x_579_){
_start:
{
if (lean_obj_tag(v_x_579_) == 0)
{
uint8_t v___x_580_; 
v___x_580_ = 0;
return v___x_580_;
}
else
{
lean_object* v_head_581_; lean_object* v_tail_582_; uint8_t v___x_583_; uint8_t v___x_584_; 
v_head_581_ = lean_ctor_get(v_x_579_, 0);
v_tail_582_ = lean_ctor_get(v_x_579_, 1);
v___x_583_ = lp_LeanReceipts_termSat(v_p_578_, v_head_581_);
v___x_584_ = lp_LeanReceipts_satOfBits(v_head_581_);
if (v___x_584_ == 0)
{
if (v___x_583_ == 0)
{
v_x_579_ = v_tail_582_;
goto _start;
}
else
{
return v___x_583_;
}
}
else
{
if (v___x_583_ == 0)
{
return v___x_584_;
}
else
{
v_x_579_ = v_tail_582_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_any___at___00check8_spec__0___boxed(lean_object* v_p_587_, lean_object* v_x_588_){
_start:
{
uint8_t v_res_589_; lean_object* v_r_590_; 
v_res_589_ = lp_LeanReceipts_List_any___at___00check8_spec__0(v_p_587_, v_x_588_);
lean_dec(v_x_588_);
lean_dec(v_p_587_);
v_r_590_ = lean_box(v_res_589_);
return v_r_590_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check8_spec__1(lean_object* v_x_591_){
_start:
{
if (lean_obj_tag(v_x_591_) == 0)
{
uint8_t v___x_592_; 
v___x_592_ = 1;
return v___x_592_;
}
else
{
lean_object* v_head_593_; lean_object* v_tail_594_; lean_object* v___x_595_; uint8_t v___x_596_; 
v_head_593_ = lean_ctor_get(v_x_591_, 0);
v_tail_594_ = lean_ctor_get(v_x_591_, 1);
v___x_595_ = lp_LeanReceipts_A8;
v___x_596_ = lp_LeanReceipts_List_any___at___00check8_spec__0(v_head_593_, v___x_595_);
if (v___x_596_ == 0)
{
return v___x_596_;
}
else
{
v_x_591_ = v_tail_594_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check8_spec__1___boxed(lean_object* v_x_598_){
_start:
{
uint8_t v_res_599_; lean_object* v_r_600_; 
v_res_599_ = lp_LeanReceipts_List_all___at___00check8_spec__1(v_x_598_);
lean_dec(v_x_598_);
v_r_600_ = lean_box(v_res_599_);
return v_r_600_;
}
}
static lean_object* _init_lp_LeanReceipts_check8___closed__0(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_unsigned_to_nat(8u);
v___x_602_ = lp_LeanReceipts_subcubes(v___x_601_);
return v___x_602_;
}
}
static uint8_t _init_lp_LeanReceipts_check8___closed__1(void){
_start:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_obj_once(&lp_LeanReceipts_check8___closed__0, &lp_LeanReceipts_check8___closed__0_once, _init_lp_LeanReceipts_check8___closed__0);
v___x_604_ = lp_LeanReceipts_List_all___at___00check8_spec__1(v___x_603_);
return v___x_604_;
}
}
static uint8_t _init_lp_LeanReceipts_check8(void){
_start:
{
uint8_t v___x_605_; 
v___x_605_ = lean_uint8_once(&lp_LeanReceipts_check8___closed__1, &lp_LeanReceipts_check8___closed__1_once, _init_lp_LeanReceipts_check8___closed__1);
return v___x_605_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00s2wall_spec__0(lean_object* v_x_632_){
_start:
{
if (lean_obj_tag(v_x_632_) == 0)
{
uint8_t v___x_633_; 
v___x_633_ = 1;
return v___x_633_;
}
else
{
lean_object* v_head_634_; lean_object* v_tail_635_; lean_object* v___x_636_; uint8_t v___x_637_; uint8_t v___x_638_; 
v_head_634_ = lean_ctor_get(v_x_632_, 0);
v_tail_635_ = lean_ctor_get(v_x_632_, 1);
v___x_636_ = ((lean_object*)(lp_LeanReceipts_List_all___at___00s2wall_spec__0___closed__6));
v___x_637_ = lp_LeanReceipts_List_any___at___00dnfVal_spec__0(v_head_634_, v___x_636_);
v___x_638_ = lp_LeanReceipts_satOfBits(v_head_634_);
if (v___x_638_ == 0)
{
if (v___x_637_ == 0)
{
v_x_632_ = v_tail_635_;
goto _start;
}
else
{
return v___x_638_;
}
}
else
{
if (v___x_637_ == 0)
{
return v___x_637_;
}
else
{
v_x_632_ = v_tail_635_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00s2wall_spec__0___boxed(lean_object* v_x_641_){
_start:
{
uint8_t v_res_642_; lean_object* v_r_643_; 
v_res_642_ = lp_LeanReceipts_List_all___at___00s2wall_spec__0(v_x_641_);
lean_dec(v_x_641_);
v_r_643_ = lean_box(v_res_642_);
return v_r_643_;
}
}
static uint8_t _init_lp_LeanReceipts_s2wall___closed__0(void){
_start:
{
lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = lp_LeanReceipts_A8;
v___x_645_ = lp_LeanReceipts_List_all___at___00s2wall_spec__0(v___x_644_);
return v___x_645_;
}
}
static uint8_t _init_lp_LeanReceipts_s2wall(void){
_start:
{
uint8_t v___x_646_; 
v___x_646_ = lean_uint8_once(&lp_LeanReceipts_s2wall___closed__0, &lp_LeanReceipts_s2wall___closed__0_once, _init_lp_LeanReceipts_s2wall___closed__0);
return v___x_646_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_dnf10(lean_object* v_n_975_){
_start:
{
lean_object* v___x_976_; lean_object* v_s_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_976_ = lean_unsigned_to_nat(10u);
v_s_977_ = lp_LeanReceipts_bitsOf(v___x_976_, v_n_975_);
v___x_978_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__2));
v___x_979_ = lp_LeanReceipts_termSat(v___x_978_, v_s_977_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; uint8_t v___x_981_; 
v___x_980_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__5));
v___x_981_ = lp_LeanReceipts_termSat(v___x_980_, v_s_977_);
if (v___x_981_ == 0)
{
lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_982_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__11));
v___x_983_ = lp_LeanReceipts_termSat(v___x_982_, v_s_977_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; uint8_t v___x_985_; 
v___x_984_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__19));
v___x_985_ = lp_LeanReceipts_termSat(v___x_984_, v_s_977_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_986_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__26));
v___x_987_ = lp_LeanReceipts_termSat(v___x_986_, v_s_977_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; uint8_t v___x_989_; 
v___x_988_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__34));
v___x_989_ = lp_LeanReceipts_termSat(v___x_988_, v_s_977_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_990_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__41));
v___x_991_ = lp_LeanReceipts_termSat(v___x_990_, v_s_977_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_992_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__47));
v___x_993_ = lp_LeanReceipts_termSat(v___x_992_, v_s_977_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; uint8_t v___x_995_; 
v___x_994_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__52));
v___x_995_ = lp_LeanReceipts_termSat(v___x_994_, v_s_977_);
if (v___x_995_ == 0)
{
lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_996_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__62));
v___x_997_ = lp_LeanReceipts_termSat(v___x_996_, v_s_977_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_998_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__70));
v___x_999_ = lp_LeanReceipts_termSat(v___x_998_, v_s_977_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__75));
v___x_1001_ = lp_LeanReceipts_termSat(v___x_1000_, v_s_977_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = ((lean_object*)(lp_LeanReceipts_dnf10___closed__81));
v___x_1003_ = lp_LeanReceipts_termSat(v___x_1002_, v_s_977_);
lean_dec(v_s_977_);
return v___x_1003_;
}
else
{
lean_dec(v_s_977_);
return v___x_1001_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_999_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_997_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_995_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_993_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_991_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_989_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_987_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_985_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_983_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_981_;
}
}
else
{
lean_dec(v_s_977_);
return v___x_979_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_dnf10___boxed(lean_object* v_n_1004_){
_start:
{
uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_res_1005_ = lp_LeanReceipts_dnf10(v_n_1004_);
lean_dec(v_n_1004_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check10_spec__0(lean_object* v_x_1007_){
_start:
{
if (lean_obj_tag(v_x_1007_) == 0)
{
uint8_t v___x_1008_; 
v___x_1008_ = 1;
return v___x_1008_;
}
else
{
lean_object* v_head_1009_; lean_object* v_tail_1010_; uint8_t v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v_head_1009_ = lean_ctor_get(v_x_1007_, 0);
v_tail_1010_ = lean_ctor_get(v_x_1007_, 1);
v___x_1011_ = lp_LeanReceipts_dnf10(v_head_1009_);
v___x_1012_ = lean_unsigned_to_nat(10u);
v___x_1013_ = lp_LeanReceipts_bitsOf(v___x_1012_, v_head_1009_);
v___x_1014_ = lp_LeanReceipts_satOfBits(v___x_1013_);
lean_dec(v___x_1013_);
if (v___x_1014_ == 0)
{
if (v___x_1011_ == 0)
{
v_x_1007_ = v_tail_1010_;
goto _start;
}
else
{
return v___x_1014_;
}
}
else
{
if (v___x_1011_ == 0)
{
return v___x_1011_;
}
else
{
v_x_1007_ = v_tail_1010_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check10_spec__0___boxed(lean_object* v_x_1017_){
_start:
{
uint8_t v_res_1018_; lean_object* v_r_1019_; 
v_res_1018_ = lp_LeanReceipts_List_all___at___00check10_spec__0(v_x_1017_);
lean_dec(v_x_1017_);
v_r_1019_ = lean_box(v_res_1018_);
return v_r_1019_;
}
}
static lean_object* _init_lp_LeanReceipts_check10___closed__0(void){
_start:
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1020_ = lean_unsigned_to_nat(1024u);
v___x_1021_ = l_List_range(v___x_1020_);
return v___x_1021_;
}
}
static uint8_t _init_lp_LeanReceipts_check10___closed__1(void){
_start:
{
lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1022_ = lean_obj_once(&lp_LeanReceipts_check10___closed__0, &lp_LeanReceipts_check10___closed__0_once, _init_lp_LeanReceipts_check10___closed__0);
v___x_1023_ = lp_LeanReceipts_List_all___at___00check10_spec__0(v___x_1022_);
return v___x_1023_;
}
}
static uint8_t _init_lp_LeanReceipts_check10(void){
_start:
{
uint8_t v___x_1024_; 
v___x_1024_ = lean_uint8_once(&lp_LeanReceipts_check10___closed__1, &lp_LeanReceipts_check10___closed__1_once, _init_lp_LeanReceipts_check10___closed__1);
return v___x_1024_;
}
}
static lean_object* _init_lp_LeanReceipts_A10___closed__0(void){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1025_ = lean_unsigned_to_nat(256u);
v___x_1026_ = lean_unsigned_to_nat(10u);
v___x_1027_ = lp_LeanReceipts_bitsOf(v___x_1026_, v___x_1025_);
return v___x_1027_;
}
}
static lean_object* _init_lp_LeanReceipts_A10___closed__1(void){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1028_ = lean_unsigned_to_nat(0u);
v___x_1029_ = lean_unsigned_to_nat(10u);
v___x_1030_ = lp_LeanReceipts_bitsOf(v___x_1029_, v___x_1028_);
return v___x_1030_;
}
}
static lean_object* _init_lp_LeanReceipts_A10___closed__2(void){
_start:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1031_ = lean_unsigned_to_nat(512u);
v___x_1032_ = lean_unsigned_to_nat(10u);
v___x_1033_ = lp_LeanReceipts_bitsOf(v___x_1032_, v___x_1031_);
return v___x_1033_;
}
}
static lean_object* _init_lp_LeanReceipts_A10___closed__3(void){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1034_ = lean_box(0);
v___x_1035_ = lean_obj_once(&lp_LeanReceipts_A10___closed__2, &lp_LeanReceipts_A10___closed__2_once, _init_lp_LeanReceipts_A10___closed__2);
v___x_1036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
lean_ctor_set(v___x_1036_, 1, v___x_1034_);
return v___x_1036_;
}
}
static lean_object* _init_lp_LeanReceipts_A10___closed__4(void){
_start:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1037_ = lean_obj_once(&lp_LeanReceipts_A10___closed__3, &lp_LeanReceipts_A10___closed__3_once, _init_lp_LeanReceipts_A10___closed__3);
v___x_1038_ = lean_obj_once(&lp_LeanReceipts_A10___closed__1, &lp_LeanReceipts_A10___closed__1_once, _init_lp_LeanReceipts_A10___closed__1);
v___x_1039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1038_);
lean_ctor_set(v___x_1039_, 1, v___x_1037_);
return v___x_1039_;
}
}
static lean_object* _init_lp_LeanReceipts_A10___closed__5(void){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1040_ = lean_obj_once(&lp_LeanReceipts_A10___closed__4, &lp_LeanReceipts_A10___closed__4_once, _init_lp_LeanReceipts_A10___closed__4);
v___x_1041_ = lean_obj_once(&lp_LeanReceipts_A10___closed__0, &lp_LeanReceipts_A10___closed__0_once, _init_lp_LeanReceipts_A10___closed__0);
v___x_1042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1041_);
lean_ctor_set(v___x_1042_, 1, v___x_1040_);
return v___x_1042_;
}
}
static lean_object* _init_lp_LeanReceipts_A10(void){
_start:
{
lean_object* v___x_1043_; 
v___x_1043_ = lean_obj_once(&lp_LeanReceipts_A10___closed__5, &lp_LeanReceipts_A10___closed__5_once, _init_lp_LeanReceipts_A10___closed__5);
return v___x_1043_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_litOf(lean_object* v_j_1044_){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; uint8_t v___x_1048_; 
v___x_1045_ = lean_unsigned_to_nat(3u);
v___x_1046_ = lean_nat_mod(v_j_1044_, v___x_1045_);
v___x_1047_ = lean_unsigned_to_nat(0u);
v___x_1048_ = lean_nat_dec_eq(v___x_1046_, v___x_1047_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1049_ = lean_unsigned_to_nat(1u);
v___x_1050_ = lean_nat_dec_eq(v___x_1046_, v___x_1049_);
lean_dec(v___x_1046_);
if (v___x_1050_ == 0)
{
uint8_t v___x_1051_; 
v___x_1051_ = 2;
return v___x_1051_;
}
else
{
uint8_t v___x_1052_; 
v___x_1052_ = 1;
return v___x_1052_;
}
}
else
{
uint8_t v___x_1053_; 
lean_dec(v___x_1046_);
v___x_1053_ = 0;
return v___x_1053_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_litOf___boxed(lean_object* v_j_1054_){
_start:
{
uint8_t v_res_1055_; lean_object* v_r_1056_; 
v_res_1055_ = lp_LeanReceipts_litOf(v_j_1054_);
lean_dec(v_j_1054_);
v_r_1056_ = lean_box(v_res_1055_);
return v_r_1056_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_patOf(lean_object* v_x_1057_, lean_object* v_x_1058_){
_start:
{
lean_object* v_zero_1059_; uint8_t v_isZero_1060_; 
v_zero_1059_ = lean_unsigned_to_nat(0u);
v_isZero_1060_ = lean_nat_dec_eq(v_x_1057_, v_zero_1059_);
if (v_isZero_1060_ == 1)
{
lean_object* v___x_1061_; 
v___x_1061_ = lean_box(0);
return v___x_1061_;
}
else
{
lean_object* v_one_1062_; lean_object* v_n_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v_one_1062_ = lean_unsigned_to_nat(1u);
v_n_1063_ = lean_nat_sub(v_x_1057_, v_one_1062_);
v___x_1064_ = lean_unsigned_to_nat(3u);
v___x_1065_ = lean_nat_mod(v_x_1058_, v___x_1064_);
v___x_1066_ = lp_LeanReceipts_litOf(v___x_1065_);
lean_dec(v___x_1065_);
v___x_1067_ = lean_nat_div(v_x_1058_, v___x_1064_);
v___x_1068_ = lp_LeanReceipts_patOf(v_n_1063_, v___x_1067_);
lean_dec(v___x_1067_);
lean_dec(v_n_1063_);
v___x_1069_ = lean_box(v___x_1066_);
v___x_1070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1069_);
lean_ctor_set(v___x_1070_, 1, v___x_1068_);
return v___x_1070_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_patOf___boxed(lean_object* v_x_1071_, lean_object* v_x_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = lp_LeanReceipts_patOf(v_x_1071_, v_x_1072_);
lean_dec(v_x_1072_);
lean_dec(v_x_1071_);
return v_res_1073_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_patCheck10(lean_object* v_j_1074_){
_start:
{
lean_object* v___x_1075_; lean_object* v_p_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v___x_1075_ = lean_unsigned_to_nat(10u);
v_p_1076_ = lp_LeanReceipts_patOf(v___x_1075_, v_j_1074_);
v___x_1077_ = lp_LeanReceipts_A10;
v___x_1078_ = lp_LeanReceipts_List_any___at___00check8_spec__0(v_p_1076_, v___x_1077_);
lean_dec(v_p_1076_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_patCheck10___boxed(lean_object* v_j_1079_){
_start:
{
uint8_t v_res_1080_; lean_object* v_r_1081_; 
v_res_1080_ = lp_LeanReceipts_patCheck10(v_j_1079_);
lean_dec(v_j_1079_);
v_r_1081_ = lean_box(v_res_1080_);
return v_r_1081_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_allPat(lean_object* v_x_1082_, lean_object* v_x_1083_){
_start:
{
lean_object* v_zero_1084_; uint8_t v_isZero_1085_; 
v_zero_1084_ = lean_unsigned_to_nat(0u);
v_isZero_1085_ = lean_nat_dec_eq(v_x_1082_, v_zero_1084_);
if (v_isZero_1085_ == 1)
{
uint8_t v___x_1086_; 
lean_dec(v_x_1082_);
v___x_1086_ = lp_LeanReceipts_patCheck10(v_x_1083_);
lean_dec(v_x_1083_);
return v___x_1086_;
}
else
{
lean_object* v_one_1087_; lean_object* v_n_1088_; uint8_t v___x_1089_; 
v_one_1087_ = lean_unsigned_to_nat(1u);
v_n_1088_ = lean_nat_sub(v_x_1082_, v_one_1087_);
lean_dec(v_x_1082_);
lean_inc(v_x_1083_);
lean_inc(v_n_1088_);
v___x_1089_ = lp_LeanReceipts_allPat(v_n_1088_, v_x_1083_);
if (v___x_1089_ == 0)
{
lean_dec(v_n_1088_);
lean_dec(v_x_1083_);
return v___x_1089_;
}
else
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1090_ = lean_unsigned_to_nat(2u);
v___x_1091_ = lean_nat_pow(v___x_1090_, v_n_1088_);
v___x_1092_ = lean_nat_add(v_x_1083_, v___x_1091_);
lean_dec(v___x_1091_);
lean_dec(v_x_1083_);
v_x_1082_ = v_n_1088_;
v_x_1083_ = v___x_1092_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_allPat___boxed(lean_object* v_x_1094_, lean_object* v_x_1095_){
_start:
{
uint8_t v_res_1096_; lean_object* v_r_1097_; 
v_res_1096_ = lp_LeanReceipts_allPat(v_x_1094_, v_x_1095_);
v_r_1097_ = lean_box(v_res_1096_);
return v_r_1097_;
}
}
static lean_object* _init_lp_LeanReceipts_A12___closed__0(void){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1098_ = lean_unsigned_to_nat(1024u);
v___x_1099_ = lean_unsigned_to_nat(12u);
v___x_1100_ = lp_LeanReceipts_bitsOf(v___x_1099_, v___x_1098_);
return v___x_1100_;
}
}
static lean_object* _init_lp_LeanReceipts_A12___closed__1(void){
_start:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1101_ = lean_unsigned_to_nat(0u);
v___x_1102_ = lean_unsigned_to_nat(12u);
v___x_1103_ = lp_LeanReceipts_bitsOf(v___x_1102_, v___x_1101_);
return v___x_1103_;
}
}
static lean_object* _init_lp_LeanReceipts_A12___closed__2(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = lean_unsigned_to_nat(2048u);
v___x_1105_ = lean_unsigned_to_nat(12u);
v___x_1106_ = lp_LeanReceipts_bitsOf(v___x_1105_, v___x_1104_);
return v___x_1106_;
}
}
static lean_object* _init_lp_LeanReceipts_A12___closed__3(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = lean_box(0);
v___x_1108_ = lean_obj_once(&lp_LeanReceipts_A12___closed__2, &lp_LeanReceipts_A12___closed__2_once, _init_lp_LeanReceipts_A12___closed__2);
v___x_1109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v___x_1107_);
return v___x_1109_;
}
}
static lean_object* _init_lp_LeanReceipts_A12___closed__4(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = lean_obj_once(&lp_LeanReceipts_A12___closed__3, &lp_LeanReceipts_A12___closed__3_once, _init_lp_LeanReceipts_A12___closed__3);
v___x_1111_ = lean_obj_once(&lp_LeanReceipts_A12___closed__1, &lp_LeanReceipts_A12___closed__1_once, _init_lp_LeanReceipts_A12___closed__1);
v___x_1112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
lean_ctor_set(v___x_1112_, 1, v___x_1110_);
return v___x_1112_;
}
}
static lean_object* _init_lp_LeanReceipts_A12___closed__5(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1113_ = lean_obj_once(&lp_LeanReceipts_A12___closed__4, &lp_LeanReceipts_A12___closed__4_once, _init_lp_LeanReceipts_A12___closed__4);
v___x_1114_ = lean_obj_once(&lp_LeanReceipts_A12___closed__0, &lp_LeanReceipts_A12___closed__0_once, _init_lp_LeanReceipts_A12___closed__0);
v___x_1115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1114_);
lean_ctor_set(v___x_1115_, 1, v___x_1113_);
return v___x_1115_;
}
}
static lean_object* _init_lp_LeanReceipts_A12(void){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_obj_once(&lp_LeanReceipts_A12___closed__5, &lp_LeanReceipts_A12___closed__5_once, _init_lp_LeanReceipts_A12___closed__5);
return v___x_1116_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_patCheck12(lean_object* v_j_1117_){
_start:
{
lean_object* v___x_1118_; lean_object* v_p_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1118_ = lean_unsigned_to_nat(12u);
v_p_1119_ = lp_LeanReceipts_patOf(v___x_1118_, v_j_1117_);
v___x_1120_ = lp_LeanReceipts_A12;
v___x_1121_ = lp_LeanReceipts_List_any___at___00check8_spec__0(v_p_1119_, v___x_1120_);
lean_dec(v_p_1119_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_patCheck12___boxed(lean_object* v_j_1122_){
_start:
{
uint8_t v_res_1123_; lean_object* v_r_1124_; 
v_res_1123_ = lp_LeanReceipts_patCheck12(v_j_1122_);
lean_dec(v_j_1122_);
v_r_1124_ = lean_box(v_res_1123_);
return v_r_1124_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_allPat12(lean_object* v_x_1125_, lean_object* v_x_1126_){
_start:
{
lean_object* v_zero_1127_; uint8_t v_isZero_1128_; 
v_zero_1127_ = lean_unsigned_to_nat(0u);
v_isZero_1128_ = lean_nat_dec_eq(v_x_1125_, v_zero_1127_);
if (v_isZero_1128_ == 1)
{
uint8_t v___x_1129_; 
lean_dec(v_x_1125_);
v___x_1129_ = lp_LeanReceipts_patCheck12(v_x_1126_);
lean_dec(v_x_1126_);
return v___x_1129_;
}
else
{
lean_object* v_one_1130_; lean_object* v_n_1131_; uint8_t v___x_1132_; 
v_one_1130_ = lean_unsigned_to_nat(1u);
v_n_1131_ = lean_nat_sub(v_x_1125_, v_one_1130_);
lean_dec(v_x_1125_);
lean_inc(v_x_1126_);
lean_inc(v_n_1131_);
v___x_1132_ = lp_LeanReceipts_allPat12(v_n_1131_, v_x_1126_);
if (v___x_1132_ == 0)
{
lean_dec(v_n_1131_);
lean_dec(v_x_1126_);
return v___x_1132_;
}
else
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = lean_unsigned_to_nat(2u);
v___x_1134_ = lean_nat_pow(v___x_1133_, v_n_1131_);
v___x_1135_ = lean_nat_add(v_x_1126_, v___x_1134_);
lean_dec(v___x_1134_);
lean_dec(v_x_1126_);
v_x_1125_ = v_n_1131_;
v_x_1126_ = v___x_1135_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_allPat12___boxed(lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
uint8_t v_res_1139_; lean_object* v_r_1140_; 
v_res_1139_ = lp_LeanReceipts_allPat12(v_x_1137_, v_x_1138_);
v_r_1140_ = lean_box(v_res_1139_);
return v_r_1140_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_A3set(lean_object* v_k_1141_){
_start:
{
uint8_t v___x_1142_; uint8_t v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1142_ = 0;
v___x_1143_ = 1;
v___x_1144_ = lean_box(v___x_1142_);
v___x_1145_ = l_List_replicateTR___redArg(v_k_1141_, v___x_1144_);
v___x_1146_ = lean_box(v___x_1142_);
v___x_1147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
lean_ctor_set(v___x_1147_, 1, v___x_1145_);
v___x_1148_ = lean_box(v___x_1142_);
v___x_1149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
lean_ctor_set(v___x_1149_, 1, v___x_1147_);
v___x_1150_ = lean_box(v___x_1143_);
lean_inc_ref(v___x_1149_);
v___x_1151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
lean_ctor_set(v___x_1151_, 1, v___x_1149_);
v___x_1152_ = lean_box(v___x_1142_);
v___x_1153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1152_);
lean_ctor_set(v___x_1153_, 1, v___x_1151_);
v___x_1154_ = lean_box(v___x_1142_);
v___x_1155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v___x_1149_);
v___x_1156_ = lean_box(v___x_1142_);
lean_inc_ref(v___x_1155_);
v___x_1157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set(v___x_1157_, 1, v___x_1155_);
v___x_1158_ = lean_box(v___x_1143_);
v___x_1159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___x_1155_);
v___x_1160_ = lean_box(0);
v___x_1161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1159_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v___x_1162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1157_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
v___x_1163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1153_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
return v___x_1163_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__0(void){
_start:
{
uint8_t v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1164_ = 0;
v___x_1165_ = lean_unsigned_to_nat(6u);
v___x_1166_ = lean_box(v___x_1164_);
v___x_1167_ = l_List_replicateTR___redArg(v___x_1165_, v___x_1166_);
return v___x_1167_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__1(void){
_start:
{
lean_object* v___x_1168_; uint8_t v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1168_ = lean_obj_once(&lp_LeanReceipts_A5___closed__0, &lp_LeanReceipts_A5___closed__0_once, _init_lp_LeanReceipts_A5___closed__0);
v___x_1169_ = 1;
v___x_1170_ = lean_box(v___x_1169_);
v___x_1171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___x_1168_);
return v___x_1171_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__2(void){
_start:
{
lean_object* v___x_1172_; uint8_t v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1172_ = lean_obj_once(&lp_LeanReceipts_A5___closed__1, &lp_LeanReceipts_A5___closed__1_once, _init_lp_LeanReceipts_A5___closed__1);
v___x_1173_ = 0;
v___x_1174_ = lean_box(v___x_1173_);
v___x_1175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
lean_ctor_set(v___x_1175_, 1, v___x_1172_);
return v___x_1175_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__3(void){
_start:
{
uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1176_ = 0;
v___x_1177_ = lean_unsigned_to_nat(8u);
v___x_1178_ = lean_box(v___x_1176_);
v___x_1179_ = l_List_replicateTR___redArg(v___x_1177_, v___x_1178_);
return v___x_1179_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__4(void){
_start:
{
uint8_t v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1180_ = 0;
v___x_1181_ = lean_unsigned_to_nat(7u);
v___x_1182_ = lean_box(v___x_1180_);
v___x_1183_ = l_List_replicateTR___redArg(v___x_1181_, v___x_1182_);
return v___x_1183_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__5(void){
_start:
{
lean_object* v___x_1184_; uint8_t v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1184_ = lean_obj_once(&lp_LeanReceipts_A5___closed__4, &lp_LeanReceipts_A5___closed__4_once, _init_lp_LeanReceipts_A5___closed__4);
v___x_1185_ = 1;
v___x_1186_ = lean_box(v___x_1185_);
v___x_1187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
lean_ctor_set(v___x_1187_, 1, v___x_1184_);
return v___x_1187_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__6(void){
_start:
{
uint8_t v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1188_ = 0;
v___x_1189_ = lean_unsigned_to_nat(5u);
v___x_1190_ = lean_box(v___x_1188_);
v___x_1191_ = l_List_replicateTR___redArg(v___x_1189_, v___x_1190_);
return v___x_1191_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__7(void){
_start:
{
lean_object* v___x_1192_; uint8_t v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1192_ = lean_obj_once(&lp_LeanReceipts_A5___closed__6, &lp_LeanReceipts_A5___closed__6_once, _init_lp_LeanReceipts_A5___closed__6);
v___x_1193_ = 1;
v___x_1194_ = lean_box(v___x_1193_);
v___x_1195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v___x_1192_);
return v___x_1195_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__8(void){
_start:
{
lean_object* v___x_1196_; uint8_t v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1196_ = lean_obj_once(&lp_LeanReceipts_A5___closed__7, &lp_LeanReceipts_A5___closed__7_once, _init_lp_LeanReceipts_A5___closed__7);
v___x_1197_ = 0;
v___x_1198_ = lean_box(v___x_1197_);
v___x_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
lean_ctor_set(v___x_1199_, 1, v___x_1196_);
return v___x_1199_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__9(void){
_start:
{
lean_object* v___x_1200_; uint8_t v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1200_ = lean_obj_once(&lp_LeanReceipts_A5___closed__8, &lp_LeanReceipts_A5___closed__8_once, _init_lp_LeanReceipts_A5___closed__8);
v___x_1201_ = 1;
v___x_1202_ = lean_box(v___x_1201_);
v___x_1203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1202_);
lean_ctor_set(v___x_1203_, 1, v___x_1200_);
return v___x_1203_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__10(void){
_start:
{
uint8_t v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1204_ = 0;
v___x_1205_ = lean_unsigned_to_nat(2u);
v___x_1206_ = lean_box(v___x_1204_);
v___x_1207_ = l_List_replicateTR___redArg(v___x_1205_, v___x_1206_);
return v___x_1207_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__11(void){
_start:
{
lean_object* v___x_1208_; uint8_t v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1208_ = lean_obj_once(&lp_LeanReceipts_A5___closed__10, &lp_LeanReceipts_A5___closed__10_once, _init_lp_LeanReceipts_A5___closed__10);
v___x_1209_ = 1;
v___x_1210_ = lean_box(v___x_1209_);
v___x_1211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
lean_ctor_set(v___x_1211_, 1, v___x_1208_);
return v___x_1211_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__12(void){
_start:
{
lean_object* v___x_1212_; uint8_t v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1212_ = lean_obj_once(&lp_LeanReceipts_A5___closed__11, &lp_LeanReceipts_A5___closed__11_once, _init_lp_LeanReceipts_A5___closed__11);
v___x_1213_ = 0;
v___x_1214_ = lean_box(v___x_1213_);
v___x_1215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v___x_1212_);
return v___x_1215_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__13(void){
_start:
{
lean_object* v___x_1216_; uint8_t v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1216_ = lean_obj_once(&lp_LeanReceipts_A5___closed__12, &lp_LeanReceipts_A5___closed__12_once, _init_lp_LeanReceipts_A5___closed__12);
v___x_1217_ = 0;
v___x_1218_ = lean_box(v___x_1217_);
v___x_1219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1218_);
lean_ctor_set(v___x_1219_, 1, v___x_1216_);
return v___x_1219_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__14(void){
_start:
{
lean_object* v___x_1220_; uint8_t v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1220_ = lean_obj_once(&lp_LeanReceipts_A5___closed__13, &lp_LeanReceipts_A5___closed__13_once, _init_lp_LeanReceipts_A5___closed__13);
v___x_1221_ = 1;
v___x_1222_ = lean_box(v___x_1221_);
v___x_1223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1222_);
lean_ctor_set(v___x_1223_, 1, v___x_1220_);
return v___x_1223_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__15(void){
_start:
{
lean_object* v___x_1224_; uint8_t v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1224_ = lean_obj_once(&lp_LeanReceipts_A5___closed__14, &lp_LeanReceipts_A5___closed__14_once, _init_lp_LeanReceipts_A5___closed__14);
v___x_1225_ = 0;
v___x_1226_ = lean_box(v___x_1225_);
v___x_1227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
lean_ctor_set(v___x_1227_, 1, v___x_1224_);
return v___x_1227_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__16(void){
_start:
{
lean_object* v___x_1228_; uint8_t v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1228_ = lean_obj_once(&lp_LeanReceipts_A5___closed__15, &lp_LeanReceipts_A5___closed__15_once, _init_lp_LeanReceipts_A5___closed__15);
v___x_1229_ = 1;
v___x_1230_ = lean_box(v___x_1229_);
v___x_1231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
lean_ctor_set(v___x_1231_, 1, v___x_1228_);
return v___x_1231_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__17(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = lean_box(0);
v___x_1233_ = lean_obj_once(&lp_LeanReceipts_A5___closed__16, &lp_LeanReceipts_A5___closed__16_once, _init_lp_LeanReceipts_A5___closed__16);
v___x_1234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
lean_ctor_set(v___x_1234_, 1, v___x_1232_);
return v___x_1234_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__18(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1235_ = lean_obj_once(&lp_LeanReceipts_A5___closed__17, &lp_LeanReceipts_A5___closed__17_once, _init_lp_LeanReceipts_A5___closed__17);
v___x_1236_ = lean_obj_once(&lp_LeanReceipts_A5___closed__9, &lp_LeanReceipts_A5___closed__9_once, _init_lp_LeanReceipts_A5___closed__9);
v___x_1237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
lean_ctor_set(v___x_1237_, 1, v___x_1235_);
return v___x_1237_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__19(void){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1238_ = lean_obj_once(&lp_LeanReceipts_A5___closed__18, &lp_LeanReceipts_A5___closed__18_once, _init_lp_LeanReceipts_A5___closed__18);
v___x_1239_ = lean_obj_once(&lp_LeanReceipts_A5___closed__5, &lp_LeanReceipts_A5___closed__5_once, _init_lp_LeanReceipts_A5___closed__5);
v___x_1240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1239_);
lean_ctor_set(v___x_1240_, 1, v___x_1238_);
return v___x_1240_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__20(void){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1241_ = lean_obj_once(&lp_LeanReceipts_A5___closed__19, &lp_LeanReceipts_A5___closed__19_once, _init_lp_LeanReceipts_A5___closed__19);
v___x_1242_ = lean_obj_once(&lp_LeanReceipts_A5___closed__3, &lp_LeanReceipts_A5___closed__3_once, _init_lp_LeanReceipts_A5___closed__3);
v___x_1243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1242_);
lean_ctor_set(v___x_1243_, 1, v___x_1241_);
return v___x_1243_;
}
}
static lean_object* _init_lp_LeanReceipts_A5___closed__21(void){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1244_ = lean_obj_once(&lp_LeanReceipts_A5___closed__20, &lp_LeanReceipts_A5___closed__20_once, _init_lp_LeanReceipts_A5___closed__20);
v___x_1245_ = lean_obj_once(&lp_LeanReceipts_A5___closed__2, &lp_LeanReceipts_A5___closed__2_once, _init_lp_LeanReceipts_A5___closed__2);
v___x_1246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1245_);
lean_ctor_set(v___x_1246_, 1, v___x_1244_);
return v___x_1246_;
}
}
static lean_object* _init_lp_LeanReceipts_A5(void){
_start:
{
lean_object* v___x_1247_; 
v___x_1247_ = lean_obj_once(&lp_LeanReceipts_A5___closed__21, &lp_LeanReceipts_A5___closed__21_once, _init_lp_LeanReceipts_A5___closed__21);
return v___x_1247_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__0(void){
_start:
{
uint8_t v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___x_1248_ = 0;
v___x_1249_ = lean_unsigned_to_nat(3u);
v___x_1250_ = lean_box(v___x_1248_);
v___x_1251_ = l_List_replicateTR___redArg(v___x_1249_, v___x_1250_);
return v___x_1251_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__1(void){
_start:
{
lean_object* v___x_1252_; uint8_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1252_ = lean_obj_once(&lp_LeanReceipts_A6___closed__0, &lp_LeanReceipts_A6___closed__0_once, _init_lp_LeanReceipts_A6___closed__0);
v___x_1253_ = 1;
v___x_1254_ = lean_box(v___x_1253_);
v___x_1255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1254_);
lean_ctor_set(v___x_1255_, 1, v___x_1252_);
return v___x_1255_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__2(void){
_start:
{
lean_object* v___x_1256_; uint8_t v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1256_ = lean_obj_once(&lp_LeanReceipts_A6___closed__1, &lp_LeanReceipts_A6___closed__1_once, _init_lp_LeanReceipts_A6___closed__1);
v___x_1257_ = 0;
v___x_1258_ = lean_box(v___x_1257_);
v___x_1259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_ctor_set(v___x_1259_, 1, v___x_1256_);
return v___x_1259_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__3(void){
_start:
{
lean_object* v___x_1260_; uint8_t v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1260_ = lean_obj_once(&lp_LeanReceipts_A6___closed__2, &lp_LeanReceipts_A6___closed__2_once, _init_lp_LeanReceipts_A6___closed__2);
v___x_1261_ = 1;
v___x_1262_ = lean_box(v___x_1261_);
v___x_1263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
lean_ctor_set(v___x_1263_, 1, v___x_1260_);
return v___x_1263_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__4(void){
_start:
{
lean_object* v___x_1264_; uint8_t v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1264_ = lean_obj_once(&lp_LeanReceipts_A6___closed__3, &lp_LeanReceipts_A6___closed__3_once, _init_lp_LeanReceipts_A6___closed__3);
v___x_1265_ = 0;
v___x_1266_ = lean_box(v___x_1265_);
v___x_1267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
lean_ctor_set(v___x_1267_, 1, v___x_1264_);
return v___x_1267_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__5(void){
_start:
{
lean_object* v___x_1268_; uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1268_ = lean_obj_once(&lp_LeanReceipts_A6___closed__4, &lp_LeanReceipts_A6___closed__4_once, _init_lp_LeanReceipts_A6___closed__4);
v___x_1269_ = 1;
v___x_1270_ = lean_box(v___x_1269_);
v___x_1271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v___x_1268_);
return v___x_1271_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__6(void){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1272_ = lean_box(0);
v___x_1273_ = lean_obj_once(&lp_LeanReceipts_A6___closed__5, &lp_LeanReceipts_A6___closed__5_once, _init_lp_LeanReceipts_A6___closed__5);
v___x_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v___x_1272_);
return v___x_1274_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__7(void){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = lean_obj_once(&lp_LeanReceipts_A6___closed__6, &lp_LeanReceipts_A6___closed__6_once, _init_lp_LeanReceipts_A6___closed__6);
v___x_1276_ = lean_obj_once(&lp_LeanReceipts_A5___closed__16, &lp_LeanReceipts_A5___closed__16_once, _init_lp_LeanReceipts_A5___closed__16);
v___x_1277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1276_);
lean_ctor_set(v___x_1277_, 1, v___x_1275_);
return v___x_1277_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__8(void){
_start:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1278_ = lean_obj_once(&lp_LeanReceipts_A6___closed__7, &lp_LeanReceipts_A6___closed__7_once, _init_lp_LeanReceipts_A6___closed__7);
v___x_1279_ = lean_obj_once(&lp_LeanReceipts_A5___closed__9, &lp_LeanReceipts_A5___closed__9_once, _init_lp_LeanReceipts_A5___closed__9);
v___x_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v___x_1278_);
return v___x_1280_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__9(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1281_ = lean_obj_once(&lp_LeanReceipts_A6___closed__8, &lp_LeanReceipts_A6___closed__8_once, _init_lp_LeanReceipts_A6___closed__8);
v___x_1282_ = lean_obj_once(&lp_LeanReceipts_A5___closed__5, &lp_LeanReceipts_A5___closed__5_once, _init_lp_LeanReceipts_A5___closed__5);
v___x_1283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v___x_1281_);
return v___x_1283_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__10(void){
_start:
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1284_ = lean_obj_once(&lp_LeanReceipts_A6___closed__9, &lp_LeanReceipts_A6___closed__9_once, _init_lp_LeanReceipts_A6___closed__9);
v___x_1285_ = lean_obj_once(&lp_LeanReceipts_A5___closed__3, &lp_LeanReceipts_A5___closed__3_once, _init_lp_LeanReceipts_A5___closed__3);
v___x_1286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1285_);
lean_ctor_set(v___x_1286_, 1, v___x_1284_);
return v___x_1286_;
}
}
static lean_object* _init_lp_LeanReceipts_A6___closed__11(void){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1287_ = lean_obj_once(&lp_LeanReceipts_A6___closed__10, &lp_LeanReceipts_A6___closed__10_once, _init_lp_LeanReceipts_A6___closed__10);
v___x_1288_ = lean_obj_once(&lp_LeanReceipts_A5___closed__2, &lp_LeanReceipts_A5___closed__2_once, _init_lp_LeanReceipts_A5___closed__2);
v___x_1289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set(v___x_1289_, 1, v___x_1287_);
return v___x_1289_;
}
}
static lean_object* _init_lp_LeanReceipts_A6(void){
_start:
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_obj_once(&lp_LeanReceipts_A6___closed__11, &lp_LeanReceipts_A6___closed__11_once, _init_lp_LeanReceipts_A6___closed__11);
return v___x_1290_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__8(void){
_start:
{
uint8_t v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1323_ = 0;
v___x_1324_ = lean_unsigned_to_nat(4u);
v___x_1325_ = lean_box(v___x_1323_);
v___x_1326_ = l_List_replicateTR___redArg(v___x_1324_, v___x_1325_);
return v___x_1326_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__9(void){
_start:
{
lean_object* v___x_1327_; uint8_t v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1327_ = lean_obj_once(&lp_LeanReceipts_A7___closed__8, &lp_LeanReceipts_A7___closed__8_once, _init_lp_LeanReceipts_A7___closed__8);
v___x_1328_ = 1;
v___x_1329_ = lean_box(v___x_1328_);
v___x_1330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
lean_ctor_set(v___x_1330_, 1, v___x_1327_);
return v___x_1330_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__10(void){
_start:
{
lean_object* v___x_1331_; uint8_t v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1331_ = lean_obj_once(&lp_LeanReceipts_A7___closed__9, &lp_LeanReceipts_A7___closed__9_once, _init_lp_LeanReceipts_A7___closed__9);
v___x_1332_ = 0;
v___x_1333_ = lean_box(v___x_1332_);
v___x_1334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1333_);
lean_ctor_set(v___x_1334_, 1, v___x_1331_);
return v___x_1334_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__11(void){
_start:
{
lean_object* v___x_1335_; uint8_t v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
v___x_1335_ = lean_obj_once(&lp_LeanReceipts_A7___closed__10, &lp_LeanReceipts_A7___closed__10_once, _init_lp_LeanReceipts_A7___closed__10);
v___x_1336_ = 0;
v___x_1337_ = lean_box(v___x_1336_);
v___x_1338_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
lean_ctor_set(v___x_1338_, 1, v___x_1335_);
return v___x_1338_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__12(void){
_start:
{
lean_object* v___x_1339_; uint8_t v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1339_ = lean_obj_once(&lp_LeanReceipts_A7___closed__11, &lp_LeanReceipts_A7___closed__11_once, _init_lp_LeanReceipts_A7___closed__11);
v___x_1340_ = 0;
v___x_1341_ = lean_box(v___x_1340_);
v___x_1342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1341_);
lean_ctor_set(v___x_1342_, 1, v___x_1339_);
return v___x_1342_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__13(void){
_start:
{
lean_object* v___x_1343_; uint8_t v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1343_ = lean_obj_once(&lp_LeanReceipts_A6___closed__2, &lp_LeanReceipts_A6___closed__2_once, _init_lp_LeanReceipts_A6___closed__2);
v___x_1344_ = 0;
v___x_1345_ = lean_box(v___x_1344_);
v___x_1346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
lean_ctor_set(v___x_1346_, 1, v___x_1343_);
return v___x_1346_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__14(void){
_start:
{
lean_object* v___x_1347_; uint8_t v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1347_ = lean_obj_once(&lp_LeanReceipts_A7___closed__13, &lp_LeanReceipts_A7___closed__13_once, _init_lp_LeanReceipts_A7___closed__13);
v___x_1348_ = 0;
v___x_1349_ = lean_box(v___x_1348_);
v___x_1350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
lean_ctor_set(v___x_1350_, 1, v___x_1347_);
return v___x_1350_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__15(void){
_start:
{
lean_object* v___x_1351_; uint8_t v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1351_ = lean_obj_once(&lp_LeanReceipts_A7___closed__14, &lp_LeanReceipts_A7___closed__14_once, _init_lp_LeanReceipts_A7___closed__14);
v___x_1352_ = 0;
v___x_1353_ = lean_box(v___x_1352_);
v___x_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
lean_ctor_set(v___x_1354_, 1, v___x_1351_);
return v___x_1354_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__23(void){
_start:
{
lean_object* v___x_1383_; uint8_t v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1383_ = lean_obj_once(&lp_LeanReceipts_A5___closed__1, &lp_LeanReceipts_A5___closed__1_once, _init_lp_LeanReceipts_A5___closed__1);
v___x_1384_ = 1;
v___x_1385_ = lean_box(v___x_1384_);
v___x_1386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
lean_ctor_set(v___x_1386_, 1, v___x_1383_);
return v___x_1386_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__24(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1387_ = lean_box(0);
v___x_1388_ = lean_obj_once(&lp_LeanReceipts_A7___closed__23, &lp_LeanReceipts_A7___closed__23_once, _init_lp_LeanReceipts_A7___closed__23);
v___x_1389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1388_);
lean_ctor_set(v___x_1389_, 1, v___x_1387_);
return v___x_1389_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__25(void){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1390_ = lean_obj_once(&lp_LeanReceipts_A7___closed__24, &lp_LeanReceipts_A7___closed__24_once, _init_lp_LeanReceipts_A7___closed__24);
v___x_1391_ = ((lean_object*)(lp_LeanReceipts_A7___closed__22));
v___x_1392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1391_);
lean_ctor_set(v___x_1392_, 1, v___x_1390_);
return v___x_1392_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__26(void){
_start:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1393_ = lean_obj_once(&lp_LeanReceipts_A7___closed__25, &lp_LeanReceipts_A7___closed__25_once, _init_lp_LeanReceipts_A7___closed__25);
v___x_1394_ = lean_obj_once(&lp_LeanReceipts_A7___closed__15, &lp_LeanReceipts_A7___closed__15_once, _init_lp_LeanReceipts_A7___closed__15);
v___x_1395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
lean_ctor_set(v___x_1395_, 1, v___x_1393_);
return v___x_1395_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__27(void){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1396_ = lean_obj_once(&lp_LeanReceipts_A7___closed__26, &lp_LeanReceipts_A7___closed__26_once, _init_lp_LeanReceipts_A7___closed__26);
v___x_1397_ = lean_obj_once(&lp_LeanReceipts_A7___closed__12, &lp_LeanReceipts_A7___closed__12_once, _init_lp_LeanReceipts_A7___closed__12);
v___x_1398_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1397_);
lean_ctor_set(v___x_1398_, 1, v___x_1396_);
return v___x_1398_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__28(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; 
v___x_1399_ = lean_obj_once(&lp_LeanReceipts_A7___closed__27, &lp_LeanReceipts_A7___closed__27_once, _init_lp_LeanReceipts_A7___closed__27);
v___x_1400_ = lean_obj_once(&lp_LeanReceipts_A6___closed__5, &lp_LeanReceipts_A6___closed__5_once, _init_lp_LeanReceipts_A6___closed__5);
v___x_1401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1401_, 0, v___x_1400_);
lean_ctor_set(v___x_1401_, 1, v___x_1399_);
return v___x_1401_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__29(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1402_ = lean_obj_once(&lp_LeanReceipts_A7___closed__28, &lp_LeanReceipts_A7___closed__28_once, _init_lp_LeanReceipts_A7___closed__28);
v___x_1403_ = lean_obj_once(&lp_LeanReceipts_A5___closed__16, &lp_LeanReceipts_A5___closed__16_once, _init_lp_LeanReceipts_A5___closed__16);
v___x_1404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
lean_ctor_set(v___x_1404_, 1, v___x_1402_);
return v___x_1404_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__30(void){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1405_ = lean_obj_once(&lp_LeanReceipts_A7___closed__29, &lp_LeanReceipts_A7___closed__29_once, _init_lp_LeanReceipts_A7___closed__29);
v___x_1406_ = lean_obj_once(&lp_LeanReceipts_A5___closed__9, &lp_LeanReceipts_A5___closed__9_once, _init_lp_LeanReceipts_A5___closed__9);
v___x_1407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v___x_1405_);
return v___x_1407_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__31(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1408_ = lean_obj_once(&lp_LeanReceipts_A7___closed__30, &lp_LeanReceipts_A7___closed__30_once, _init_lp_LeanReceipts_A7___closed__30);
v___x_1409_ = lean_obj_once(&lp_LeanReceipts_A5___closed__3, &lp_LeanReceipts_A5___closed__3_once, _init_lp_LeanReceipts_A5___closed__3);
v___x_1410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1409_);
lean_ctor_set(v___x_1410_, 1, v___x_1408_);
return v___x_1410_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__32(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1411_ = lean_obj_once(&lp_LeanReceipts_A7___closed__31, &lp_LeanReceipts_A7___closed__31_once, _init_lp_LeanReceipts_A7___closed__31);
v___x_1412_ = ((lean_object*)(lp_LeanReceipts_A7___closed__7));
v___x_1413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1412_);
lean_ctor_set(v___x_1413_, 1, v___x_1411_);
return v___x_1413_;
}
}
static lean_object* _init_lp_LeanReceipts_A7___closed__33(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1414_ = lean_obj_once(&lp_LeanReceipts_A7___closed__32, &lp_LeanReceipts_A7___closed__32_once, _init_lp_LeanReceipts_A7___closed__32);
v___x_1415_ = lean_obj_once(&lp_LeanReceipts_A5___closed__2, &lp_LeanReceipts_A5___closed__2_once, _init_lp_LeanReceipts_A5___closed__2);
v___x_1416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
lean_ctor_set(v___x_1416_, 1, v___x_1414_);
return v___x_1416_;
}
}
static lean_object* _init_lp_LeanReceipts_A7(void){
_start:
{
lean_object* v___x_1417_; 
v___x_1417_ = lean_obj_once(&lp_LeanReceipts_A7___closed__33, &lp_LeanReceipts_A7___closed__33_once, _init_lp_LeanReceipts_A7___closed__33);
return v___x_1417_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_dnf8n(lean_object* v_n_1645_){
_start:
{
lean_object* v___x_1646_; lean_object* v_s_1647_; lean_object* v___x_1648_; uint8_t v___x_1649_; 
v___x_1646_ = lean_unsigned_to_nat(8u);
v_s_1647_ = lp_LeanReceipts_bitsOf(v___x_1646_, v_n_1645_);
v___x_1648_ = ((lean_object*)(lp_LeanReceipts_dnf8n___closed__0));
v___x_1649_ = lp_LeanReceipts_termSat(v___x_1648_, v_s_1647_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; uint8_t v___x_1651_; 
v___x_1650_ = ((lean_object*)(lp_LeanReceipts_dnf8n___closed__4));
v___x_1651_ = lp_LeanReceipts_termSat(v___x_1650_, v_s_1647_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = ((lean_object*)(lp_LeanReceipts_dnf8n___closed__8));
v___x_1653_ = lp_LeanReceipts_termSat(v___x_1652_, v_s_1647_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; uint8_t v___x_1655_; 
v___x_1654_ = ((lean_object*)(lp_LeanReceipts_dnf8n___closed__11));
v___x_1655_ = lp_LeanReceipts_termSat(v___x_1654_, v_s_1647_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; uint8_t v___x_1657_; 
v___x_1656_ = ((lean_object*)(lp_LeanReceipts_dnf8n___closed__14));
v___x_1657_ = lp_LeanReceipts_termSat(v___x_1656_, v_s_1647_);
if (v___x_1657_ == 0)
{
lean_object* v___x_1658_; uint8_t v___x_1659_; 
v___x_1658_ = ((lean_object*)(lp_LeanReceipts_dnf8n___closed__17));
v___x_1659_ = lp_LeanReceipts_termSat(v___x_1658_, v_s_1647_);
lean_dec(v_s_1647_);
return v___x_1659_;
}
else
{
lean_dec(v_s_1647_);
return v___x_1657_;
}
}
else
{
lean_dec(v_s_1647_);
return v___x_1655_;
}
}
else
{
lean_dec(v_s_1647_);
return v___x_1653_;
}
}
else
{
lean_dec(v_s_1647_);
return v___x_1651_;
}
}
else
{
lean_dec(v_s_1647_);
return v___x_1649_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_dnf8n___boxed(lean_object* v_n_1660_){
_start:
{
uint8_t v_res_1661_; lean_object* v_r_1662_; 
v_res_1661_ = lp_LeanReceipts_dnf8n(v_n_1660_);
lean_dec(v_n_1660_);
v_r_1662_ = lean_box(v_res_1661_);
return v_r_1662_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00check8full_spec__0(lean_object* v_x_1663_){
_start:
{
if (lean_obj_tag(v_x_1663_) == 0)
{
uint8_t v___x_1664_; 
v___x_1664_ = 1;
return v___x_1664_;
}
else
{
lean_object* v_head_1665_; lean_object* v_tail_1666_; uint8_t v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
v_head_1665_ = lean_ctor_get(v_x_1663_, 0);
v_tail_1666_ = lean_ctor_get(v_x_1663_, 1);
v___x_1667_ = lp_LeanReceipts_dnf8n(v_head_1665_);
v___x_1668_ = lean_unsigned_to_nat(8u);
v___x_1669_ = lp_LeanReceipts_bitsOf(v___x_1668_, v_head_1665_);
v___x_1670_ = lp_LeanReceipts_satOfBits(v___x_1669_);
lean_dec(v___x_1669_);
if (v___x_1670_ == 0)
{
if (v___x_1667_ == 0)
{
v_x_1663_ = v_tail_1666_;
goto _start;
}
else
{
return v___x_1670_;
}
}
else
{
if (v___x_1667_ == 0)
{
return v___x_1667_;
}
else
{
v_x_1663_ = v_tail_1666_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00check8full_spec__0___boxed(lean_object* v_x_1673_){
_start:
{
uint8_t v_res_1674_; lean_object* v_r_1675_; 
v_res_1674_ = lp_LeanReceipts_List_all___at___00check8full_spec__0(v_x_1673_);
lean_dec(v_x_1673_);
v_r_1675_ = lean_box(v_res_1674_);
return v_r_1675_;
}
}
static lean_object* _init_lp_LeanReceipts_check8full___closed__0(void){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1676_ = lean_unsigned_to_nat(256u);
v___x_1677_ = l_List_range(v___x_1676_);
return v___x_1677_;
}
}
static uint8_t _init_lp_LeanReceipts_check8full___closed__1(void){
_start:
{
lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1678_ = lean_obj_once(&lp_LeanReceipts_check8full___closed__0, &lp_LeanReceipts_check8full___closed__0_once, _init_lp_LeanReceipts_check8full___closed__0);
v___x_1679_ = lp_LeanReceipts_List_all___at___00check8full_spec__0(v___x_1678_);
return v___x_1679_;
}
}
static uint8_t _init_lp_LeanReceipts_check8full(void){
_start:
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_uint8_once(&lp_LeanReceipts_check8full___closed__1, &lp_LeanReceipts_check8full___closed__1_once, _init_lp_LeanReceipts_check8full___closed__1);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorIdx___impl(lean_object* v_x_1681_){
_start:
{
lean_object* v___x_1682_; 
v___x_1682_ = lean_obj_tag_nat(v_x_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorIdx___impl___boxed(lean_object* v_x_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = lp_LeanReceipts_Shape_ctorIdx___impl(v_x_1683_);
lean_dec(v_x_1683_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorElim___redArg(lean_object* v_t_1685_, lean_object* v_k_1686_){
_start:
{
switch(lean_obj_tag(v_t_1685_))
{
case 3:
{
lean_object* v_s_1687_; lean_object* v___x_1688_; 
v_s_1687_ = lean_ctor_get(v_t_1685_, 0);
lean_inc(v_s_1687_);
lean_dec_ref_known(v_t_1685_, 1);
v___x_1688_ = lean_apply_1(v_k_1686_, v_s_1687_);
return v___x_1688_;
}
case 4:
{
lean_object* v_a_1689_; lean_object* v_b_1690_; lean_object* v___x_1691_; 
v_a_1689_ = lean_ctor_get(v_t_1685_, 0);
lean_inc(v_a_1689_);
v_b_1690_ = lean_ctor_get(v_t_1685_, 1);
lean_inc(v_b_1690_);
lean_dec_ref_known(v_t_1685_, 2);
v___x_1691_ = lean_apply_2(v_k_1686_, v_a_1689_, v_b_1690_);
return v___x_1691_;
}
case 5:
{
lean_object* v_a_1692_; lean_object* v_b_1693_; lean_object* v___x_1694_; 
v_a_1692_ = lean_ctor_get(v_t_1685_, 0);
lean_inc(v_a_1692_);
v_b_1693_ = lean_ctor_get(v_t_1685_, 1);
lean_inc(v_b_1693_);
lean_dec_ref_known(v_t_1685_, 2);
v___x_1694_ = lean_apply_2(v_k_1686_, v_a_1692_, v_b_1693_);
return v___x_1694_;
}
default: 
{
lean_dec(v_t_1685_);
return v_k_1686_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorElim(lean_object* v_motive_1695_, lean_object* v_ctorIdx_1696_, lean_object* v_t_1697_, lean_object* v_h_1698_, lean_object* v_k_1699_){
_start:
{
lean_object* v___x_1700_; 
v___x_1700_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1697_, v_k_1699_);
return v___x_1700_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_ctorElim___boxed(lean_object* v_motive_1701_, lean_object* v_ctorIdx_1702_, lean_object* v_t_1703_, lean_object* v_h_1704_, lean_object* v_k_1705_){
_start:
{
lean_object* v_res_1706_; 
v_res_1706_ = lp_LeanReceipts_Shape_ctorElim(v_motive_1701_, v_ctorIdx_1702_, v_t_1703_, v_h_1704_, v_k_1705_);
lean_dec(v_ctorIdx_1702_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_v_elim___redArg(lean_object* v_t_1707_, lean_object* v_v_1708_){
_start:
{
lean_object* v___x_1709_; 
v___x_1709_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1707_, v_v_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_v_elim(lean_object* v_motive_1710_, lean_object* v_t_1711_, lean_object* v_h_1712_, lean_object* v_v_1713_){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1711_, v_v_1713_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_f_elim___redArg(lean_object* v_t_1715_, lean_object* v_f_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1715_, v_f_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_f_elim(lean_object* v_motive_1718_, lean_object* v_t_1719_, lean_object* v_h_1720_, lean_object* v_f_1721_){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1719_, v_f_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_fail_elim___redArg(lean_object* v_t_1723_, lean_object* v_fail_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1723_, v_fail_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_fail_elim(lean_object* v_motive_1726_, lean_object* v_t_1727_, lean_object* v_h_1728_, lean_object* v_fail_1729_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1727_, v_fail_1729_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_neg_elim___redArg(lean_object* v_t_1731_, lean_object* v_neg_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1731_, v_neg_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_neg_elim(lean_object* v_motive_1734_, lean_object* v_t_1735_, lean_object* v_h_1736_, lean_object* v_neg_1737_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1735_, v_neg_1737_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_and_elim___redArg(lean_object* v_t_1739_, lean_object* v_and_1740_){
_start:
{
lean_object* v___x_1741_; 
v___x_1741_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1739_, v_and_1740_);
return v___x_1741_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_and_elim(lean_object* v_motive_1742_, lean_object* v_t_1743_, lean_object* v_h_1744_, lean_object* v_and_1745_){
_start:
{
lean_object* v___x_1746_; 
v___x_1746_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1743_, v_and_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_or_elim___redArg(lean_object* v_t_1747_, lean_object* v_or_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1747_, v_or_1748_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Shape_or_elim(lean_object* v_motive_1750_, lean_object* v_t_1751_, lean_object* v_h_1752_, lean_object* v_or_1753_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = lp_LeanReceipts_Shape_ctorElim___redArg(v_t_1751_, v_or_1753_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_shapeOf(lean_object* v_x_1755_){
_start:
{
switch(lean_obj_tag(v_x_1755_))
{
case 0:
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_box(1);
return v___x_1756_;
}
case 3:
{
lean_object* v_f_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1765_; 
v_f_1757_ = lean_ctor_get(v_x_1755_, 0);
v_isSharedCheck_1765_ = !lean_is_exclusive(v_x_1755_);
if (v_isSharedCheck_1765_ == 0)
{
v___x_1759_ = v_x_1755_;
v_isShared_1760_ = v_isSharedCheck_1765_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_f_1757_);
lean_dec(v_x_1755_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1765_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v___x_1761_; lean_object* v___x_1763_; 
v___x_1761_ = lp_LeanReceipts_shapeOf(v_f_1757_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 0, v___x_1761_);
v___x_1763_ = v___x_1759_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v___x_1761_);
v___x_1763_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
return v___x_1763_;
}
}
}
case 4:
{
lean_object* v_f_1766_; lean_object* v_g_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1776_; 
v_f_1766_ = lean_ctor_get(v_x_1755_, 0);
v_g_1767_ = lean_ctor_get(v_x_1755_, 1);
v_isSharedCheck_1776_ = !lean_is_exclusive(v_x_1755_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1769_ = v_x_1755_;
v_isShared_1770_ = v_isSharedCheck_1776_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_g_1767_);
lean_inc(v_f_1766_);
lean_dec(v_x_1755_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1776_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1774_; 
v___x_1771_ = lp_LeanReceipts_shapeOf(v_f_1766_);
v___x_1772_ = lp_LeanReceipts_shapeOf(v_g_1767_);
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 1, v___x_1772_);
lean_ctor_set(v___x_1769_, 0, v___x_1771_);
v___x_1774_ = v___x_1769_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v___x_1771_);
lean_ctor_set(v_reuseFailAlloc_1775_, 1, v___x_1772_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
case 5:
{
lean_object* v_f_1777_; lean_object* v_g_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1787_; 
v_f_1777_ = lean_ctor_get(v_x_1755_, 0);
v_g_1778_ = lean_ctor_get(v_x_1755_, 1);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_x_1755_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1780_ = v_x_1755_;
v_isShared_1781_ = v_isSharedCheck_1787_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_g_1778_);
lean_inc(v_f_1777_);
lean_dec(v_x_1755_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1787_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1785_; 
v___x_1782_ = lp_LeanReceipts_shapeOf(v_f_1777_);
v___x_1783_ = lp_LeanReceipts_shapeOf(v_g_1778_);
if (v_isShared_1781_ == 0)
{
lean_ctor_set(v___x_1780_, 1, v___x_1783_);
lean_ctor_set(v___x_1780_, 0, v___x_1782_);
v___x_1785_ = v___x_1780_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1782_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v___x_1783_);
v___x_1785_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
return v___x_1785_;
}
}
}
default: 
{
lean_object* v___x_1788_; 
lean_dec(v_x_1755_);
v___x_1788_ = lean_box(0);
return v___x_1788_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_negDepth(lean_object* v_x_1789_){
_start:
{
lean_object* v_a_1791_; lean_object* v_b_1792_; 
switch(lean_obj_tag(v_x_1789_))
{
case 3:
{
lean_object* v_s_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v_s_1796_ = lean_ctor_get(v_x_1789_, 0);
v___x_1797_ = lean_unsigned_to_nat(1u);
v___x_1798_ = lp_LeanReceipts_negDepth(v_s_1796_);
v___x_1799_ = lean_nat_add(v___x_1797_, v___x_1798_);
lean_dec(v___x_1798_);
return v___x_1799_;
}
case 4:
{
lean_object* v_a_1800_; lean_object* v_b_1801_; 
v_a_1800_ = lean_ctor_get(v_x_1789_, 0);
v_b_1801_ = lean_ctor_get(v_x_1789_, 1);
v_a_1791_ = v_a_1800_;
v_b_1792_ = v_b_1801_;
goto v___jp_1790_;
}
case 5:
{
lean_object* v_a_1802_; lean_object* v_b_1803_; 
v_a_1802_ = lean_ctor_get(v_x_1789_, 0);
v_b_1803_ = lean_ctor_get(v_x_1789_, 1);
v_a_1791_ = v_a_1802_;
v_b_1792_ = v_b_1803_;
goto v___jp_1790_;
}
default: 
{
lean_object* v___x_1804_; 
v___x_1804_ = lean_unsigned_to_nat(0u);
return v___x_1804_;
}
}
v___jp_1790_:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v___x_1793_ = lp_LeanReceipts_negDepth(v_a_1791_);
v___x_1794_ = lp_LeanReceipts_negDepth(v_b_1792_);
v___x_1795_ = lean_nat_dec_le(v___x_1793_, v___x_1794_);
if (v___x_1795_ == 0)
{
lean_dec(v___x_1794_);
return v___x_1793_;
}
else
{
lean_dec(v___x_1793_);
return v___x_1794_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_negDepth___boxed(lean_object* v_x_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = lp_LeanReceipts_negDepth(v_x_1805_);
lean_dec(v_x_1805_);
return v_res_1806_;
}
}
static lean_object* _init_lp_LeanReceipts_A12w___closed__0(void){
_start:
{
lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2729_ = ((lean_object*)(lp_LeanReceipts_off12));
v___x_2730_ = ((lean_object*)(lp_LeanReceipts_wpts12));
v___x_2731_ = l_List_appendTR___redArg(v___x_2730_, v___x_2729_);
return v___x_2731_;
}
}
static lean_object* _init_lp_LeanReceipts_A12w(void){
_start:
{
lean_object* v___x_2732_; 
v___x_2732_ = lean_obj_once(&lp_LeanReceipts_A12w___closed__0, &lp_LeanReceipts_A12w___closed__0_once, _init_lp_LeanReceipts_A12w___closed__0);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00load12_spec__0(lean_object* v_p_2733_, lean_object* v_x_2734_, lean_object* v_x_2735_){
_start:
{
if (lean_obj_tag(v_x_2735_) == 0)
{
return v_x_2734_;
}
else
{
lean_object* v_head_2736_; lean_object* v_tail_2737_; lean_object* v_fst_2738_; lean_object* v_snd_2739_; uint8_t v___x_2740_; 
v_head_2736_ = lean_ctor_get(v_x_2735_, 0);
v_tail_2737_ = lean_ctor_get(v_x_2735_, 1);
v_fst_2738_ = lean_ctor_get(v_head_2736_, 0);
v_snd_2739_ = lean_ctor_get(v_head_2736_, 1);
v___x_2740_ = lp_LeanReceipts_termSat(v_p_2733_, v_fst_2738_);
if (v___x_2740_ == 0)
{
v_x_2735_ = v_tail_2737_;
goto _start;
}
else
{
lean_object* v___x_2742_; 
v___x_2742_ = lean_nat_add(v_x_2734_, v_snd_2739_);
lean_dec(v_x_2734_);
v_x_2734_ = v___x_2742_;
v_x_2735_ = v_tail_2737_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00load12_spec__0___boxed(lean_object* v_p_2744_, lean_object* v_x_2745_, lean_object* v_x_2746_){
_start:
{
lean_object* v_res_2747_; 
v_res_2747_ = lp_LeanReceipts_List_foldl___at___00load12_spec__0(v_p_2744_, v_x_2745_, v_x_2746_);
lean_dec(v_x_2746_);
lean_dec(v_p_2744_);
return v_res_2747_;
}
}
static lean_object* _init_lp_LeanReceipts_load12___closed__0(void){
_start:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2748_ = ((lean_object*)(lp_LeanReceipts_wts12));
v___x_2749_ = ((lean_object*)(lp_LeanReceipts_wpts12));
v___x_2750_ = l_List_zipWith___at___00List_zip_spec__0___redArg(v___x_2749_, v___x_2748_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_load12(lean_object* v_p_2751_){
_start:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; 
v___x_2752_ = lean_unsigned_to_nat(0u);
v___x_2753_ = lean_obj_once(&lp_LeanReceipts_load12___closed__0, &lp_LeanReceipts_load12___closed__0_once, _init_lp_LeanReceipts_load12___closed__0);
v___x_2754_ = lp_LeanReceipts_List_foldl___at___00load12_spec__0(v_p_2751_, v___x_2752_, v___x_2753_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_load12___boxed(lean_object* v_p_2755_){
_start:
{
lean_object* v_res_2756_; 
v_res_2756_ = lp_LeanReceipts_load12(v_p_2755_);
lean_dec(v_p_2755_);
return v_res_2756_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_any___at___00wCheck12_spec__0(lean_object* v_p_2757_, lean_object* v_x_2758_){
_start:
{
if (lean_obj_tag(v_x_2758_) == 0)
{
uint8_t v___x_2759_; 
v___x_2759_ = 0;
return v___x_2759_;
}
else
{
lean_object* v_head_2760_; lean_object* v_tail_2761_; uint8_t v___x_2762_; 
v_head_2760_ = lean_ctor_get(v_x_2758_, 0);
v_tail_2761_ = lean_ctor_get(v_x_2758_, 1);
v___x_2762_ = lp_LeanReceipts_termSat(v_p_2757_, v_head_2760_);
if (v___x_2762_ == 0)
{
v_x_2758_ = v_tail_2761_;
goto _start;
}
else
{
return v___x_2762_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_any___at___00wCheck12_spec__0___boxed(lean_object* v_p_2764_, lean_object* v_x_2765_){
_start:
{
uint8_t v_res_2766_; lean_object* v_r_2767_; 
v_res_2766_ = lp_LeanReceipts_List_any___at___00wCheck12_spec__0(v_p_2764_, v_x_2765_);
lean_dec(v_x_2765_);
lean_dec(v_p_2764_);
v_r_2767_ = lean_box(v_res_2766_);
return v_r_2767_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_wCheck12(lean_object* v_j_2768_){
_start:
{
lean_object* v___x_2769_; lean_object* v_p_2770_; lean_object* v___x_2771_; uint8_t v___x_2772_; 
v___x_2769_ = lean_unsigned_to_nat(10u);
v_p_2770_ = lp_LeanReceipts_patOf(v___x_2769_, v_j_2768_);
v___x_2771_ = ((lean_object*)(lp_LeanReceipts_off12));
v___x_2772_ = lp_LeanReceipts_List_any___at___00wCheck12_spec__0(v_p_2770_, v___x_2771_);
if (v___x_2772_ == 0)
{
lean_object* v___x_2773_; lean_object* v___x_2774_; uint8_t v___x_2775_; 
v___x_2773_ = lp_LeanReceipts_load12(v_p_2770_);
lean_dec(v_p_2770_);
v___x_2774_ = lean_unsigned_to_nat(2u);
v___x_2775_ = lean_nat_dec_le(v___x_2773_, v___x_2774_);
lean_dec(v___x_2773_);
return v___x_2775_;
}
else
{
lean_dec(v_p_2770_);
return v___x_2772_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_wCheck12___boxed(lean_object* v_j_2776_){
_start:
{
uint8_t v_res_2777_; lean_object* v_r_2778_; 
v_res_2777_ = lp_LeanReceipts_wCheck12(v_j_2776_);
lean_dec(v_j_2776_);
v_r_2778_ = lean_box(v_res_2777_);
return v_r_2778_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_allW12(lean_object* v_x_2779_, lean_object* v_x_2780_){
_start:
{
lean_object* v_zero_2781_; uint8_t v_isZero_2782_; 
v_zero_2781_ = lean_unsigned_to_nat(0u);
v_isZero_2782_ = lean_nat_dec_eq(v_x_2779_, v_zero_2781_);
if (v_isZero_2782_ == 1)
{
uint8_t v___x_2783_; 
lean_dec(v_x_2779_);
v___x_2783_ = lp_LeanReceipts_wCheck12(v_x_2780_);
lean_dec(v_x_2780_);
return v___x_2783_;
}
else
{
lean_object* v_one_2784_; lean_object* v_n_2785_; uint8_t v___x_2786_; 
v_one_2784_ = lean_unsigned_to_nat(1u);
v_n_2785_ = lean_nat_sub(v_x_2779_, v_one_2784_);
lean_dec(v_x_2779_);
lean_inc(v_x_2780_);
lean_inc(v_n_2785_);
v___x_2786_ = lp_LeanReceipts_allW12(v_n_2785_, v_x_2780_);
if (v___x_2786_ == 0)
{
lean_dec(v_n_2785_);
lean_dec(v_x_2780_);
return v___x_2786_;
}
else
{
lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; 
v___x_2787_ = lean_unsigned_to_nat(2u);
v___x_2788_ = lean_nat_pow(v___x_2787_, v_n_2785_);
v___x_2789_ = lean_nat_add(v_x_2780_, v___x_2788_);
lean_dec(v___x_2788_);
lean_dec(v_x_2780_);
v_x_2779_ = v_n_2785_;
v_x_2780_ = v___x_2789_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_allW12___boxed(lean_object* v_x_2791_, lean_object* v_x_2792_){
_start:
{
uint8_t v_res_2793_; lean_object* v_r_2794_; 
v_res_2793_ = lp_LeanReceipts_allW12(v_x_2791_, v_x_2792_);
v_r_2794_ = lean_box(v_res_2793_);
return v_r_2794_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanReceipts_LeanReceipts_Statement(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_LeanReceipts_check7 = _init_lp_LeanReceipts_check7();
lp_LeanReceipts_A8 = _init_lp_LeanReceipts_A8();
lean_mark_persistent(lp_LeanReceipts_A8);
lp_LeanReceipts_check8 = _init_lp_LeanReceipts_check8();
lp_LeanReceipts_s2wall = _init_lp_LeanReceipts_s2wall();
lp_LeanReceipts_check10 = _init_lp_LeanReceipts_check10();
lp_LeanReceipts_A10 = _init_lp_LeanReceipts_A10();
lean_mark_persistent(lp_LeanReceipts_A10);
lp_LeanReceipts_A12 = _init_lp_LeanReceipts_A12();
lean_mark_persistent(lp_LeanReceipts_A12);
lp_LeanReceipts_A5 = _init_lp_LeanReceipts_A5();
lean_mark_persistent(lp_LeanReceipts_A5);
lp_LeanReceipts_A6 = _init_lp_LeanReceipts_A6();
lean_mark_persistent(lp_LeanReceipts_A6);
lp_LeanReceipts_A7 = _init_lp_LeanReceipts_A7();
lean_mark_persistent(lp_LeanReceipts_A7);
lp_LeanReceipts_check8full = _init_lp_LeanReceipts_check8full();
lp_LeanReceipts_A12w = _init_lp_LeanReceipts_A12w();
lean_mark_persistent(lp_LeanReceipts_A12w);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
