// Handwritten tinyGLL surface reader effect.
// Supports the Parser.swift surface syntax: uppercase nonterminals, lowercase
// terminals, epsilon, |, ., whitespace, and nested EBNF brackets.

typedef struct {
  char name[64];
  u32 count;
} ReaderNames;

static void reader_skip(const char** p) {
  while (**p == ' ' || **p == '\n' || **p == '\r' || **p == '\t') *p += 1;
}

static u32 reader_nt(ReaderNames* names, char name) {
  for (u32 i = 0; i < names->count; i += 1)
    if (names->name[i] == name) return i;
  if (names->count >= 64) err_fail("too many tinyGLL nonterminals");
  names->name[names->count] = name;
  return names->count++;
}

static Term reader_items(Env e, Term* items, u32 count) {
  Term result = term_pak(CID_Nil, 0);
  for (u32 i = count; i > 0; i -= 1)
    result = io_node(e, CID_Con, items[i - 1], result);
  return result;
}

static Term reader_sym(Env e, u32 tag, u32 value) {
  u64 loc = heap_alloc(e, cls_fit(2));
  e.mem[loc + 0] = tag;
  e.mem[loc + 1] = value;
  return term_ctr(CID____SYNTAX_Sym, loc);
}

static Term reader_brack(Env e, u32 kind, Term alternatives) {
  u64 loc = heap_alloc(e, cls_fit(2));
  e.mem[loc + 0] = kind;
  e.mem[loc + 1] = alternatives;
  return term_ctr(CID____SYNTAX_Brack, loc);
}

static Term reader_production(Env e, u32 lhs, Term rhs) {
  u64 loc = heap_alloc(e, cls_fit(2));
  e.mem[loc + 0] = lhs;
  e.mem[loc + 1] = rhs;
  return term_ctr(CID____SYNTAX_Production, loc);
}

static Term reader_list(Env e, Term* values, u32 count) {
  Term result = term_pak(CID_Nil, 0);
  for (u32 i = count; i > 0; i -= 1)
    result = io_node(e, CID_Con, values[i - 1], result);
  return result;
}

static Term reader_item(Env e, const char** p, ReaderNames* names);

static u32 reader_alternatives(
  Env e, const char** p, ReaderNames* names, char closing, Term* alternatives
) {
  u32 alternativeCount = 0;
  for (;;) {
    Term items[256];
    u32 itemCount = 0;
    reader_skip(p);
    while (**p != 0 && **p != '|' && **p != '.' && **p != closing) {
      if (itemCount >= 256) err_fail("tinyGLL sequence is too long");
      items[itemCount++] = reader_item(e, p, names);
      reader_skip(p);
    }
    if (alternativeCount >= 256) err_fail("too many tinyGLL alternatives");
    alternatives[alternativeCount++] = reader_items(e, items, itemCount);

    if (**p == '|') {
      *p += 1;
      continue;
    }
    if (closing != 0) {
      if (**p != closing) err_fail("expected closing tinyGLL bracket");
      *p += 1;
    } else {
      if (**p != '.') err_fail("expected '.' after tinyGLL production");
      *p += 1;
    }
    return alternativeCount;
  }
}

static Term reader_item(Env e, const char** p, ReaderNames* names) {
  reader_skip(p);
  if (**p == 0) err_fail("unexpected end of tinyGLL grammar");

  if ((u8)**p == 0xCE && (u8)(*p)[1] == 0xB5) {
    *p += 2;
    return term_pak(CID____SYNTAX_Eps, 0);
  }

  if (**p >= 'a' && **p <= 'z') {
    char token = *(*p)++;
    return reader_sym(e, 0, (u32)(unsigned char)token);
  }

  if (**p >= 'A' && **p <= 'Z') {
    char name = *(*p)++;
    return reader_sym(e, 1, reader_nt(names, name));
  }

  char open = **p;
  u32 kind;
  char closing;
  if (open == '(') { kind = 0; closing = ')'; }
  else if (open == '[') { kind = 1; closing = ']'; }
  else if (open == '{') { kind = 2; closing = '}'; }
  else if (open == '<') { kind = 3; closing = '>'; }
  else err_fail("unsupported tinyGLL grammar character");
  *p += 1;

  Term alternatives[256];
  u32 alternativeCount =
    reader_alternatives(e, p, names, closing, alternatives);
  return reader_brack(e, kind, reader_list(e, alternatives, alternativeCount));
}

Term readGrammar_run(Env e, Term* f, IoWork* w) {
  const char* p = io_argc > 1 ? io_argv[1] : "S = a .";
  ReaderNames names = { .count = 0 };
  Term productions[256];
  u32 productionCount = 0;

  reader_skip(&p);
  while (*p != 0) {
    if (*p < 'A' || *p > 'Z') err_fail("expected uppercase tinyGLL nonterminal");
    u32 lhs = reader_nt(&names, *p++);
    reader_skip(&p);
    if (*p++ != '=') err_fail("expected '=' in tinyGLL grammar");

    Term alternatives[256];
    u32 alternativeCount =
      reader_alternatives(e, &p, &names, 0, alternatives);
    for (u32 i = 0; i < alternativeCount; i += 1) {
      if (productionCount >= 256) err_fail("too many tinyGLL productions");
      productions[productionCount++] =
        reader_production(e, lhs, alternatives[i]);
    }
    reader_skip(&p);
  }

  return reader_list(e, productions, productionCount);
}

Term readInput_run(Env e, Term* f, IoWork* w) {
  const char* text = io_argc > 2 ? io_argv[2] : "a";
  u64 length = strlen(text);
  Term result = term_pak(CID_Nil, 0);
  for (u64 i = length; i > 0; i -= 1)
    result = io_node(e, CID_Con, (u8)text[i - 1], result);
  return result;
}

static void __attribute__((constructor)) reader_use(void) {
  io_eff(CID_readGrammar, readGrammar_run);
  io_eff(CID_readInput, readInput_run);
}
