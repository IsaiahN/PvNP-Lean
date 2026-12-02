s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['accreditation', 'conformity assessment', 'inspector general', 'ombudsman',
          'whistleblowing', 'protected disclosure', 'judicial review', 'appellate',
          'separation of powers', 'independent regulator', 'central bank independence',
          'three lines of defense', 'internal audit', 'meta science', 'meta research',
          'sunshine regulation', 'freedom of information', 'disclosure requirement',
          'auditor independence', 'supervisory board']:
    print(w.ljust(30), s.count(w))
